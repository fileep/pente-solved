//! An independent re-checker of the certificate format (docs/lab/cert-format.md) that uses ONLY the engine's rules
//! (board.rs): `Position` make / undo, `is_legal`, `winner`, `last_captured`, `tables().sym`, and cells converted
//! with `idx` / `col_of` / `row_of`. It shares no code with certcheck: the two must give the same verdict on every
//! certificate the tests produce (goldens, false goldens, emitter output, corruptions, random flips).
use pente_core::board::*;
use pente_core::threat::flip_side;

pub fn to_chk(i: usize) -> u16 {
    (19 * row_of(i) + col_of(i)) as u16
}
pub fn from_chk(c: u16) -> usize {
    idx(c as usize % 19, c as usize / 19)
}

#[derive(Clone)]
struct Anchor {
    cells: [u8; 361],
    cap1: u8,
    cap2: u8,
    to_move: u8,
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
}
impl Rd<'_> {
    fn u8(&mut self) -> Result<u8, String> {
        let v = *self.b.get(self.at).ok_or("truncated")?;
        self.at += 1;
        Ok(v)
    }
    fn u16(&mut self) -> Result<u16, String> {
        Ok(self.u8()? as u16 + 256 * self.u8()? as u16)
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(self.u16()? as u32 + 65536 * self.u16()? as u32)
    }
}

fn sym_chk(s: usize, c: u16) -> u16 {
    to_chk(tables().sym[s][from_chk(c)] as usize)
}

/// An engine position with exactly the anchor's stones, captures and side to move (stones placed by make in an
/// order that captures nothing; None if no such order is found or a placement wins).
fn build(a: &Anchor) -> Option<Position> {
    let mut p = Position::new(false);
    let mut left: Vec<(u16, u8)> = (0..361u16).filter(|&c| a.cells[c as usize] != 0).map(|c| (c, a.cells[c as usize])).collect();
    while !left.is_empty() {
        let mut progress = false;
        let mut k = 0;
        while k < left.len() {
            let (c, v) = left[k];
            p.to_move = v;
            p.make(from_chk(c));
            if p.last_captured() == 0 && p.winner == 0 {
                left.swap_remove(k);
                progress = true;
            } else {
                p.undo();
                k += 1;
            }
        }
        if !progress {
            return None;
        }
    }
    p.captures[1] = a.cap1;
    p.captures[2] = a.cap2;
    p.to_move = a.to_move;
    Some(p)
}

fn measure(p: &Position) -> i64 {
    let empties = (0..361u16).filter(|&c| p.board[from_chk(c)] == EMPTY).count() as i64;
    empties + 2 * (10 - p.captures[1] as i64 - p.captures[2] as i64)
}

/// Whether Player 1 playing d now (the side flipped if needed) wins at once.
fn p1_wins_at(p: &mut Position, d: usize) -> bool {
    let flip = p.to_move != 1;
    if flip {
        flip_side(p);
    }
    p.make(d);
    let w = p.winner == 1;
    p.undo();
    if flip {
        flip_side(p);
    }
    w
}

#[derive(Clone, Copy)]
enum Def {
    None,
    Win(usize),
    T(usize, usize),
}

struct Re<'a> {
    anchors: &'a [Anchor],
}

impl Re<'_> {
    fn item(&self, b: &[u8], off: usize, p: &mut Position, depth: u32) -> Result<usize, String> {
        if depth > 400 {
            return Err("depth".into());
        }
        let mut r = Rd { b, at: off };
        let tag = r.u8()?;
        if tag & 0xFC == 0x80 {
            let m = ((tag & 1) as u16) * 256 + r.u8()? as u16;
            if p.to_move != 1 {
                return Err("P1 item with Player 2 to move".into());
            }
            if m >= 361 {
                return Err("cell range".into());
            }
            let c = from_chk(m);
            if !p.is_legal(c) {
                return Err(format!("illegal {}", cell_name(c)));
            }
            p.make(c);
            let won = p.winner == 1;
            let res = if tag & 2 != 0 {
                if won { Ok(r.at) } else { Err(format!("{} does not win", cell_name(c))) }
            } else if won {
                Err("unmarked win".into())
            } else {
                self.item(b, r.at, p, depth + 1)
            };
            p.undo();
            return res;
        }
        match tag {
            0x01 => self.p2(b, r.at, p, Def::None, depth),
            0x02 => {
                let d = r.u16()?;
                if d >= 361 {
                    return Err("default range".into());
                }
                self.p2(b, r.at, p, Def::Win(from_chk(d)), depth)
            }
            0x07 => {
                let n = r.u32()? as usize;
                let s = r.at;
                if b.len() < s || b.len() - s < n {
                    return Err("template truncated".into());
                }
                self.p2(b, s + n, p, Def::T(s, s + n), depth)
            }
            0x03 => {
                let s = r.u8()? as usize;
                let t = r.u32()? as usize;
                if s >= 8 || t >= self.anchors.len() {
                    return Err("bad REF".into());
                }
                let a = &self.anchors[t];
                if a.to_move != p.to_move || a.cap1 != p.captures[1] || a.cap2 != p.captures[2] {
                    return Err("REF state differs".into());
                }
                for c in 0..361u16 {
                    if a.cells[sym_chk(s, c) as usize] != p.board[from_chk(c)] {
                        return Err("REF board differs".into());
                    }
                }
                Ok(r.at)
            }
            0x0F => Err("hole".into()),
            t => Err(format!("bad tag {t:#04x}")),
        }
    }

    fn p2(&self, b: &[u8], off: usize, p: &mut Position, def: Def, depth: u32) -> Result<usize, String> {
        if p.to_move != 2 {
            return Err("P2 item with Player 1 to move".into());
        }
        let cells: Vec<usize> = (0..361u16).map(from_chk).filter(|&c| p.board[c] == EMPTY).collect();
        if cells.is_empty() {
            return Err("no replies".into());
        }
        if let Def::Win(d) = def {
            if !p.is_legal(d) || !p1_wins_at(p, d) {
                return Err("default does not win".into());
            }
        }
        let mut off = off;
        let mut run_end = 0usize;
        for &c in &cells {
            let rc = to_chk(c) as usize;
            p.make(c);
            if p.winner == 2 {
                p.undo();
                return Err(format!("reply {} wins for Player 2", cell_name(c)));
            }
            let mut use_def = rc < run_end;
            if !use_def {
                let t = *b.get(off).ok_or("truncated slot")?;
                match t {
                    0x04 => {
                        off += 1;
                        use_def = true;
                    }
                    0x05 => {
                        let mut r = Rd { b, at: off + 1 };
                        let e = r.u16()? as usize;
                        if e <= rc || e > 361 {
                            p.undo();
                            return Err("bad run".into());
                        }
                        run_end = e;
                        off += 3;
                        use_def = true;
                    }
                    0x08 => {
                        run_end = 361;
                        off += 1;
                        use_def = true;
                    }
                    _ => {}
                }
            }
            let res = if use_def {
                match def {
                    Def::None => Err("DEF without a default".to_string()),
                    Def::Win(d) => {
                        if d == c {
                            Err("DEF on the default cell".to_string())
                        } else if p.last_captured() != 0 {
                            Err(format!("DEF on a capturing reply {}", cell_name(c)))
                        } else {
                            // the local rule's lemma, checked on the real board: d still wins after the reply
                            assert!(p1_wins_at(p, d), "DEF lemma failed: {} after {}", cell_name(d), cell_name(c));
                            Ok(off)
                        }
                    }
                    Def::T(s, e) => match self.item(&b[..e], s, p, depth + 1) {
                        Ok(o) if o == e => Ok(off),
                        Ok(_) => Err("template length".to_string()),
                        Err(x) => Err(x),
                    },
                }
            } else {
                self.item(b, off, p, depth + 1)
            };
            p.undo();
            off = res?;
        }
        Ok(off)
    }
}

/// The verdict: Ok(number of assumptions) or Err(reason).
pub fn recheck(b: &[u8]) -> Result<usize, String> {
    let mut r = Rd { b, at: 0 };
    if b.len() < 16 || &b[..8] != b"PENTCERT" {
        return Err("magic".into());
    }
    r.at = 8;
    if r.u16()? != 1 || r.u16()? != 1 || r.u8()? != 1 || r.u8()? != 0 {
        return Err("header".into());
    }
    let n = r.u16()? as usize;
    if n > 400 {
        return Err("root too long".into());
    }
    let mut root = Position::new(false);
    for i in 0..n {
        let m = r.u16()?;
        if m >= 361 || !root.is_legal(from_chk(m)) {
            return Err(format!("root move {i} illegal"));
        }
        root.make(from_chk(m));
        if root.winner != 0 {
            return Err(format!("root move {i} wins"));
        }
    }
    let mut anchors: Vec<Anchor> = Vec::new();
    let mut assumptions = 0;
    let mut last_root = false;
    let mut segments = 0;
    let read_anchor = |r: &mut Rd| -> Result<Anchor, String> {
        let to_move = r.u8()?;
        let cap1 = r.u8()?;
        let cap2 = r.u8()?;
        if !(1..=2).contains(&to_move) || cap1 > 4 || cap2 > 4 {
            return Err("bad position".into());
        }
        let mut a = Anchor { cells: [0; 361], cap1, cap2, to_move };
        for v in [1u8, 2] {
            let k = r.u16()?;
            for _ in 0..k {
                let c = r.u16()?;
                if c >= 361 {
                    return Err("cell range".into());
                }
                a.cells[c as usize] = v;
            }
        }
        Ok(a)
    };
    let same_root = |a: &Anchor| a.to_move == root.to_move && a.cap1 == root.captures[1] && a.cap2 == root.captures[2] && (0..361u16).all(|c| a.cells[c as usize] == root.board[from_chk(c)]);
    loop {
        match r.u8()? {
            b'S' => {
                let a = read_anchor(&mut r)?;
                let len = r.u32()? as usize;
                if len == 0 || len > 1 << 26 || b.len() - r.at < len {
                    return Err("body length".into());
                }
                let body = &b[r.at..r.at + len];
                r.at += len;
                let mut p = build(&a).ok_or("anchor not constructible")?;
                let re = Re { anchors: &anchors };
                let end = re.item(body, 0, &mut p, 0)?;
                if end != len {
                    return Err("body has extra bytes".into());
                }
                last_root = same_root(&a);
                anchors.push(a);
                segments += 1;
            }
            b'A' => {
                let a = read_anchor(&mut r)?;
                let p = build(&a).ok_or("assumption not constructible")?;
                if measure(&p) >= measure(&root) {
                    return Err("assumption not smaller".into());
                }
                anchors.push(a);
                assumptions += 1;
                last_root = false;
            }
            b'M' => {
                let len = r.u32()? as usize;
                if len > 1 << 26 || b.len() - r.at < len {
                    return Err("meta length".into());
                }
                r.at += len;
            }
            b'E' => {
                let k = r.u32()? as u64 + ((r.u32()? as u64) << 32);
                if k != anchors.len() as u64 {
                    return Err("end count".into());
                }
                if r.at != b.len() {
                    return Err("trailing bytes".into());
                }
                if segments == 0 || !last_root {
                    return Err("last anchor is not the root's segment".into());
                }
                return Ok(assumptions);
            }
            t => return Err(format!("bad record {t:#04x}")),
        }
    }
}
