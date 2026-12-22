//! A fast copy of certcheck's item check for templates (no anchors), used only by the certificate writer to decide
//! which replies a template covers. Untrusted: the certificate is checked afterwards. Same method as
//! formal/PenteCert/Fast.lean: each player's stones are six 64-bit words, bit 20*y + x (column 19 stays empty), so
//! all cells are tested for a five or a capture at once. Rules 1 or 2 (`passes`).
use certcheck::rules::Pos as CPos;

#[derive(Clone, Copy, PartialEq, Eq)]
struct V([u64; 6]);
const Z: V = V([0; 6]);

impl V {
    #[inline(always)]
    fn zip(self, o: V, f: impl Fn(u64, u64) -> u64) -> V {
        V(std::array::from_fn(|i| f(self.0[i], o.0[i])))
    }
    #[inline(always)]
    fn and(self, o: V) -> V {
        self.zip(o, |a, b| a & b)
    }
    #[inline(always)]
    fn or(self, o: V) -> V {
        self.zip(o, |a, b| a | b)
    }
    #[inline(always)]
    fn andn(self, o: V) -> V {
        self.zip(o, |a, b| a & !b)
    }
    #[inline(always)]
    fn zero(self) -> bool {
        self.0.iter().fold(0, |a, b| a | b) == 0
    }
    #[inline(always)]
    fn dn(self, k: u32) -> V {
        V(std::array::from_fn(|i| self.0[i] >> k | if i < 5 { self.0[i + 1] << (64 - k) } else { 0 }))
    }
    /// up by 0 < k < 128, k != 64
    #[inline(always)]
    fn up(self, k: u32) -> V {
        let (w, r) = ((k / 64) as usize, k % 64);
        V(std::array::from_fn(|i| if i >= w { self.0[i - w] << r | if i > w { self.0[i - w - 1] >> (64 - r) } else { 0 } } else { 0 }))
    }
    #[inline(always)]
    fn has(self, i: i32) -> bool {
        (0..384).contains(&i) && self.0[i as usize / 64] >> (i as usize % 64) & 1 != 0
    }
    #[inline(always)]
    fn set(&mut self, i: i32) {
        self.0[i as usize / 64] |= 1 << (i as usize % 64);
    }
    #[inline(always)]
    fn clear(&mut self, i: i32) {
        self.0[i as usize / 64] &= !(1 << (i as usize % 64));
    }
}

#[inline(always)]
fn bit(c: usize) -> i32 {
    (c + c / 19) as i32
}

/// A position; s[0] Player 1's stones, s[1] Player 2's.
#[derive(Clone, Copy)]
pub struct B {
    s: [V; 2],
    cap: [u32; 2],
    turn: usize,
}

const DIRS: [i32; 4] = [1, 20, 21, 19];

/// A cell of e completes five or more of s.
#[inline(always)]
fn any_five(s: V, e: V) -> bool {
    DIRS.iter().any(|&d| {
        let d = d as u32;
        let p = s.and(s.dn(d));
        if p.zero() {
            return false;
        }
        let q = p.and(s.dn(2 * d));
        let mut a = p.dn(d).and(p.up(2 * d));
        if !q.zero() {
            let f = p.and(p.dn(2 * d));
            a = a.or(f.dn(d)).or(f.up(4 * d)).or(q.dn(d).and(s.up(d))).or(s.dn(d).and(q.up(3 * d)));
        }
        !a.and(e).zero()
    })
}

/// Cells from which own captures a pair of opp.
#[inline(always)]
fn cap_cells(own: V, opp: V) -> V {
    let mut r = Z;
    for d in DIRS {
        let d = d as u32;
        let p = opp.and(opp.dn(d));
        if !p.zero() {
            r = r.or(p.dn(d).and(own.dn(3 * d))).or(p.up(2 * d).and(own.up(3 * d)));
        }
    }
    r
}

fn board() -> &'static V {
    static B: std::sync::OnceLock<V> = std::sync::OnceLock::new();
    B.get_or_init(|| {
        let mut v = Z;
        (0..361).for_each(|c| v.set(bit(c)));
        v
    })
}

impl B {
    pub fn new(p: &CPos) -> B {
        let mut b = B { s: [Z; 2], cap: [p.cap1 as u32, p.cap2 as u32], turn: p.to_move as usize - 1 };
        for c in 0..361 {
            if p.cells[c] != 0 {
                b.s[p.cells[c] as usize - 1].set(bit(c));
            }
        }
        b
    }
    pub fn passed(mut self) -> B {
        self.turn ^= 1;
        self
    }
    #[inline(always)]
    fn empty(&self) -> V {
        board().andn(self.s[0].or(self.s[1]))
    }
    /// after the side to move plays cell c (empty)
    pub fn play(mut self, c: usize) -> B {
        let (i, p) = (bit(c), self.turn);
        let (own, opp) = (self.s[p], self.s[p ^ 1]);
        for d in DIRS {
            for d in [d, -d] {
                if opp.has(i + d) && opp.has(i + 2 * d) && own.has(i + 3 * d) {
                    self.s[p ^ 1].clear(i + d);
                    self.s[p ^ 1].clear(i + 2 * d);
                    self.cap[p] += 1;
                }
            }
        }
        self.s[p].set(i);
        self.turn ^= 1;
        self
    }
    /// player p wins at once on cell c (empty)
    fn wins(&self, p: usize, c: usize) -> bool {
        let (i, s) = (bit(c), self.s[p]);
        let run = |d: i32| (1..5).take_while(|&k| s.has(i + k * d)).count();
        if DIRS.iter().any(|&d| run(d) + run(-d) >= 4) {
            return true;
        }
        let mut q = *self;
        q.turn = p;
        q.play(c).cap[p] >= 5
    }
}

/// The offset after the item at `o`, or None if it does not check.
pub fn item(buf: &[u8], o: usize, b: &B, passes: bool) -> Option<usize> {
    let t = *buf.get(o)?;
    if t & 0xFC == 0x80 {
        let m = (t as usize & 1) << 8 | *buf.get(o + 1)? as usize;
        if b.turn != 0 || m >= 361 || !b.empty().has(bit(m)) {
            return None;
        }
        let won = b.wins(0, m);
        return if t & 2 != 0 {
            won.then_some(o + 2)
        } else if won {
            None
        } else {
            item(buf, o + 2, &b.play(m), passes)
        };
    }
    if b.turn != 1 {
        return None;
    }
    let u16le = |o: usize| Some(*buf.get(o)? as usize | (*buf.get(o + 1)? as usize) << 8);
    enum D {
        No,
        Win,
        T(usize, usize),
    }
    let e = b.empty();
    if e.zero() || any_five(b.s[1], e) {
        return None;
    }
    let cc = cap_cells(b.s[1], b.s[0]);
    let cce = cc.and(e);
    if !cce.zero() && b.cap[1] + 8 >= 5 && (0..361).any(|c| cce.has(bit(c)) && b.wins(1, c)) {
        return None;
    }
    let mut bad = Z;
    let (mut o, d) = match t {
        0x01 => (o + 1, D::No),
        0x02 => {
            let d = u16le(o + 1)?;
            if d >= 361 || !e.has(bit(d)) || !b.wins(0, d) {
                return None;
            }
            bad = cc;
            bad.set(bit(d));
            (o + 3, D::Win)
        }
        0x07 => {
            let n = u16le(o + 1)? | u16le(o + 3)? << 16;
            (o + 5 + n, D::T(o + 5, o + 5 + n))
        }
        _ => return None,
    };
    let dflt = |c: usize| match d {
        D::No => false,
        D::Win => !bad.has(bit(c)),
        D::T(s, t) => item(buf, s, &b.play(c), passes) == Some(t),
    };
    let mut end = 0;
    for c in 0..361 {
        if !e.has(bit(c)) {
            continue;
        }
        if c < end {
            if !dflt(c) {
                return None;
            }
            continue;
        }
        let t = *buf.get(o)?;
        match t {
            0x04 => o += 1,
            0x05 => {
                end = u16le(o + 1)?;
                if end <= c || end > 361 {
                    return None;
                }
                o += 3;
            }
            0x08 => {
                end = 361;
                o += 1;
            }
            _ => {
                o = item(buf, o, &b.play(c), passes)?;
                continue;
            }
        }
        if !dflt(c) {
            return None;
        }
        if t == 0x08 && matches!(d, D::Win) {
            // the rest at once
            let (w, r) = (bit(c) as usize / 64, bit(c) as usize % 64);
            let mut x = bad.and(e);
            x.0[..w].fill(0);
            x.0[w] &= u64::MAX << r;
            if !x.zero() {
                return None;
            }
            break;
        }
    }
    if passes {
        match d {
            D::Win => {}
            D::No => o = item(buf, o, &b.passed(), passes)?,
            D::T(s, t) => {
                if item(buf, s, &b.passed(), passes) != Some(t) {
                    return None;
                }
            }
        }
    }
    Some(o)
}
