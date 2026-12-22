//! Untrusted: the statistics walker behind `certcheck stats`. It walks a certificate the way `check` does (same
//! slot rules, same plays), but counts instead of deciding: holes are counted and skipped, the first other error
//! of a segment ends that segment's walk and is reported. Its result type has no ACCEPTED: the only verdict
//! `stats` prints comes from running the trusted `check::check_file`.
use crate::check::*;
use crate::rules::*;
use crate::sym::sym_cell;
use std::io::Read;

/// Counts of one certificate.
#[derive(Clone, Debug, Default)]
pub struct Census {
    /// the header's rules number (2: Player 2 may pass)
    pub rules: u16,
    /// rules 2: passes answered by the default move, by the template, by an explicit item
    pub passes: [u64; 3],
    pub bytes: u64,
    pub segments: u64,
    pub assumptions: u64,
    pub meta_bytes: u64,
    /// items by kind: P1, P1WIN, P2, P2D, P2T, REF, HOLE, other
    pub items: [u64; 8],
    /// bytes by item kind (an item's own bytes: tag and fields; a P2T's template counted under P2T)
    pub item_bytes: [u64; 8],
    /// slots: DEF, DEFTO, DEFREST, and their bytes
    pub slot_tags: [u64; 3],
    pub slot_bytes: u64,
    /// replies of Player 2 nodes (P2, P2D, P2T): total, refuted by a default, refuted by an explicit item
    pub replies: [u64; 3],
    pub replies_def: [u64; 3],
    pub replies_explicit: [u64; 3],
    pub replies_min: u64,
    pub replies_max: u64,
    /// explicit slots per Player 2 node: 0, 1, 2-3, 4-7, 8-15, 16-63, 64+
    pub explicit_hist: [u64; 7],
    /// template instances checked (P2T DEF replies)
    pub template_instances: u64,
    pub max_depth: u32,
    pub depth_sum: u64,
    pub depth_n: u64,
    /// plays (`rules::play`) and `wins_at` calls the checker makes; plays by where they happen: P1 moves,
    /// explicit replies of P2 / P2D / P2T nodes, template instances
    pub plays: u64,
    pub wins_tests: u64,
    pub plays_by: [u64; 5],
    pub ref_compares: u64,
    pub refs_sym: u64,
    /// REFs by symmetry s
    pub refs_by_sym: [u64; 8],
    /// positions the checker visits (REFs count once, DEF replies not at all)
    pub checked: u64,
    /// the root's tree with every REF expanded (saturating) and its log2; a DEF reply counts as one node (a P2D
    /// DEF) or as its template's tree (a P2T DEF)
    pub tree: u128,
    pub tree_log2: f64,
    /// the trees as stored: every segment's tree with its REFs as single nodes (DEF replies counted as in `tree`),
    /// summed over all segments; `tree / tree_stored` is what REF sharing saves
    pub tree_stored: u128,
    /// per anchor: referenced how often
    pub ref_count: Vec<u64>,
    pub anchor_bytes: Vec<u64>,
    pub holes: u64,
    pub hole_sites: Vec<String>,
    /// errors other than holes (first per segment), with the record index
    pub errors: Vec<String>,
    pub root_moves: Vec<u16>,
    pub seconds: f64,
    /// how Player 1's immediate wins end (stats only): P1WIN items, P2D defaults per node, and P2D defaults weighted
    /// by the replies they cover; each as [five in a row only, fifth captured pair only, both]
    pub win_kind: [u64; 3],
    pub def_kind: [u64; 3],
    pub def_kind_replies: [u64; 3],
}

/// Stats only: 0 five in a row, 1 the fifth captured pair, 2 both (call only where `wins_at(pos, 1, c)` holds).
fn win_kind_of(pos: &Pos, c: u16) -> usize {
    let five = five_through(pos, c, 1);
    let caps = cap_of(pos, 1) + count_caps(pos, c, 1) >= 5;
    match (five, caps) {
        (true, false) => 0,
        (false, true) => 1,
        _ => 2,
    }
}

pub const KIND_NAMES: [&str; 8] = ["P1", "P1WIN", "P2", "P2D", "P2T", "REF", "HOLE", "other"];

struct Walk<'a> {
    c: &'a mut Census,
    anchors: &'a [Pos],
    /// expanded tree size per anchor
    tree_of: &'a [u128],
    record: u64,
}

type W<T> = Result<T, (usize, Why)>;

fn byte(b: &[u8], o: usize) -> W<u8> {
    b.get(o).copied().ok_or((o, Why::Truncated))
}
fn u16le(b: &[u8], o: usize) -> W<u16> {
    Ok(byte(b, o)? as u16 | (byte(b, o + 1)? as u16) << 8)
}
fn u32le(b: &[u8], o: usize) -> W<u32> {
    Ok(u16le(b, o)? as u32 | (u16le(b, o + 2)? as u32) << 16)
}

#[derive(Clone, Copy)]
enum D {
    None,
    Win(u16),
    T(usize, usize),
}

impl Walk<'_> {
    /// Walks one item; returns (offset after it, tree size with REFs expanded, tree size with REFs as one node).
    fn item(&mut self, b: &[u8], off: usize, pos: &Pos, depth: u32) -> W<(usize, u128, u128)> {
        if depth > MAX_DEPTH {
            return Err((off, Why::Depth));
        }
        self.c.checked += 1;
        self.c.max_depth = self.c.max_depth.max(depth);
        self.c.depth_sum += depth as u64;
        self.c.depth_n += 1;
        let tag = byte(b, off)?;
        if tag & 0xFC == TAG_P1 {
            let m = ((tag & 1) as u16) << 8 | byte(b, off + 1)? as u16;
            let win = tag & 2 != 0;
            let k = if win { 1 } else { 0 };
            self.c.items[k] += 1;
            self.c.item_bytes[k] += 2;
            if pos.to_move != 1 || m as usize >= NCELLS || !legal(pos, m) {
                return Err((off, Why::Illegal));
            }
            self.c.wins_tests += 1;
            let won = wins_at(pos, 1, m);
            if win {
                if won {
                    self.c.win_kind[win_kind_of(pos, m)] += 1;
                }
                return if won { Ok((off + 2, 1, 1)) } else { Err((off, Why::NotWon)) };
            }
            if won {
                return Err((off, Why::MoveWinsUnmarked));
            }
            self.c.plays += 1;
            self.c.plays_by[0] += 1;
            let (o, t, l) = self.item(b, off + 2, &play(pos, m), depth + 1)?;
            return Ok((o, t.saturating_add(1), l.saturating_add(1)));
        }
        match tag {
            TAG_P2 => {
                self.c.items[2] += 1;
                self.c.item_bytes[2] += 1;
                self.p2(b, off + 1, pos, D::None, depth, 0)
            }
            TAG_P2D => {
                self.c.items[3] += 1;
                self.c.item_bytes[3] += 3;
                let d = u16le(b, off + 1)?;
                self.p2(b, off + 3, pos, D::Win(d), depth, 1)
            }
            TAG_P2T => {
                self.c.items[4] += 1;
                let n = u32le(b, off + 1)? as usize;
                self.c.item_bytes[4] += 5 + n as u64;
                let s = off + 5;
                if n > b.len().saturating_sub(s) {
                    return Err((off, Why::Truncated));
                }
                self.p2(b, s + n, pos, D::T(s, s + n), depth, 2)
            }
            TAG_REF => {
                self.c.items[5] += 1;
                self.c.item_bytes[5] += 6;
                let s = byte(b, off + 1)?;
                let t = u32le(b, off + 2)? as usize;
                if s >= 8 {
                    return Err((off, Why::RefSym));
                }
                if t >= self.anchors.len() {
                    return Err((off, Why::RefTarget));
                }
                self.c.ref_compares += 1;
                if s != 0 {
                    self.c.refs_sym += 1;
                }
                self.c.refs_by_sym[s as usize] += 1;
                if t < self.c.ref_count.len() {
                    self.c.ref_count[t] += 1;
                }
                if !same_under(pos, s, &self.anchors[t]) {
                    return Err((off, Why::RefMismatch));
                }
                Ok((off + 6, self.tree_of.get(t).copied().unwrap_or(1), 1))
            }
            TAG_HOLE => {
                self.c.items[6] += 1;
                self.c.item_bytes[6] += 1;
                self.c.holes += 1;
                if self.c.hole_sites.len() < 10 {
                    self.c.hole_sites.push(format!("record {} offset {off} (depth {depth})", self.record));
                }
                Ok((off + 1, 1, 1))
            }
            _ => {
                self.c.items[7] += 1;
                Err((off, if tag == TAG_LEMMA { Why::Lemma } else { Why::BadTag(tag) }))
            }
        }
    }

    fn p2(&mut self, b: &[u8], off: usize, pos: &Pos, d: D, depth: u32, kind: usize) -> W<(usize, u128, u128)> {
        if pos.to_move != 2 {
            return Err((off, Why::WrongSide));
        }
        if let D::Win(dd) = d {
            self.c.wins_tests += 1;
            if !(legal(pos, dd) && wins_at(pos, 1, dd)) {
                return Err((off, Why::DefaultNotWin));
            }
        }
        let dkind = if let D::Win(dd) = d { Some(win_kind_of(pos, dd)) } else { None };
        let mut off = off;
        let mut run_end = 0usize;
        let (mut n, mut ndef, mut nexp) = (0u64, 0u64, 0u64);
        let mut tree: u128 = 1;
        let mut local: u128 = 1;
        for cell in 0..NCELLS {
            if pos.cells[cell] != EMPTY {
                continue;
            }
            let r = cell as u16;
            n += 1;
            self.c.wins_tests += 1;
            if wins_at(pos, 2, r) {
                return Err((off, Why::P2Wins(r)));
            }
            let mut def = cell < run_end;
            if !def {
                let tag = byte(b, off)?;
                if tag == SLOT_DEF {
                    self.c.slot_tags[0] += 1;
                    self.c.slot_bytes += 1;
                    off += 1;
                    def = true;
                } else if tag == SLOT_DEFTO {
                    self.c.slot_tags[1] += 1;
                    self.c.slot_bytes += 3;
                    let e = u16le(b, off + 1)? as usize;
                    if e <= cell || e > NCELLS {
                        return Err((off, Why::RunRange));
                    }
                    run_end = e;
                    off += 3;
                    def = true;
                } else if tag == SLOT_DEFREST {
                    self.c.slot_tags[2] += 1;
                    self.c.slot_bytes += 1;
                    run_end = NCELLS;
                    off += 1;
                    def = true;
                }
            }
            if def {
                ndef += 1;
                match d {
                    D::None => return Err((off, Why::DefWithoutDefault)),
                    D::Win(dd) => {
                        if r == dd {
                            return Err((off, Why::DefOnDefault(r)));
                        }
                        if count_caps(pos, r, 2) != 0 {
                            return Err((off, Why::DefCaptures(r)));
                        }
                        tree = tree.saturating_add(1);
                        local = local.saturating_add(1);
                    }
                    D::T(s, e) => {
                        self.c.template_instances += 1;
                        self.c.plays += 1;
                        self.c.plays_by[4] += 1;
                        let (o, t, l) = self.item(&b[..e], s, &play(pos, r), depth + 1)?;
                        if o != e {
                            return Err((o, Why::TemplateLength));
                        }
                        tree = tree.saturating_add(t);
                        local = local.saturating_add(l);
                    }
                }
            } else {
                nexp += 1;
                self.c.plays += 1;
                self.c.plays_by[1 + kind] += 1;
                let (o, t, l) = self.item(b, off, &play(pos, r), depth + 1)?;
                off = o;
                tree = tree.saturating_add(t);
                local = local.saturating_add(l);
            }
        }
        if n == 0 {
            return Err((off, Why::NoReplies));
        }
        if self.c.rules == RULES_PASS {
            let q = pass(pos);
            match d {
                D::Win(_) => {
                    self.c.passes[0] += 1;
                    tree = tree.saturating_add(1);
                    local = local.saturating_add(1);
                }
                D::T(s, e) => {
                    self.c.passes[1] += 1;
                    let (o, t, l) = self.item(&b[..e], s, &q, depth + 1)?;
                    if o != e {
                        return Err((o, Why::TemplateLength));
                    }
                    tree = tree.saturating_add(t);
                    local = local.saturating_add(l);
                }
                D::None => {
                    self.c.passes[2] += 1;
                    let (o, t, l) = self.item(b, off, &q, depth + 1)?;
                    off = o;
                    tree = tree.saturating_add(t);
                    local = local.saturating_add(l);
                }
            }
        }
        self.c.replies[kind] += n;
        self.c.replies_def[kind] += ndef;
        if let Some(k) = dkind {
            self.c.def_kind[k] += 1;
            self.c.def_kind_replies[k] += ndef;
        }
        self.c.replies_explicit[kind] += nexp;
        self.c.replies_min = if self.c.replies_min == 0 { n } else { self.c.replies_min.min(n) };
        self.c.replies_max = self.c.replies_max.max(n);
        let h = match nexp {
            0 => 0,
            1 => 1,
            2..=3 => 2,
            4..=7 => 3,
            8..=15 => 4,
            16..=63 => 5,
            _ => 6,
        };
        self.c.explicit_hist[h] += 1;
        Ok((off, tree, local))
    }
}

fn read_exact<R: Read>(r: &mut R, n: usize, at: &mut u64) -> Result<Vec<u8>, String> {
    let mut v = vec![0u8; n];
    r.read_exact(&mut v).map_err(|e| format!("read error at byte {at}: {e}"))?;
    *at += n as u64;
    Ok(v)
}

/// Walks a certificate and counts. Err only when the framing cannot be read at all.
pub fn census_file<R: Read>(mut r: R) -> Result<Census, String> {
    let t0 = std::time::Instant::now();
    let mut at = 0u64;
    let mut c = Census::default();
    let h = read_exact(&mut r, 16, &mut at)?;
    if h[..8] != MAGIC {
        return Err("not a certificate (bad magic)".into());
    }
    c.rules = u16::from_le_bytes([h[10], h[11]]);
    let n = u16::from_le_bytes([h[14], h[15]]) as usize;
    let rm = read_exact(&mut r, 2 * n, &mut at)?;
    c.root_moves = rm.chunks_exact(2).map(|x| u16::from_le_bytes([x[0], x[1]])).collect();
    let mut anchors: Vec<Pos> = Vec::new();
    let mut tree_of: Vec<u128> = Vec::new();
    let mut record = 0u64;
    loop {
        let tag = read_exact(&mut r, 1, &mut at)?[0];
        match tag {
            REC_SEGMENT | REC_ASSUME => {
                let hd = read_exact(&mut r, 3, &mut at)?;
                let mut pos = Pos { cells: [EMPTY; NCELLS], cap1: hd[1], cap2: hd[2], to_move: hd[0] };
                for colour in [1u8, 2] {
                    let k = read_exact(&mut r, 2, &mut at)?;
                    let k = u16::from_le_bytes([k[0], k[1]]) as usize;
                    let cells = read_exact(&mut r, 2 * k, &mut at)?;
                    for x in cells.chunks_exact(2) {
                        let cc = u16::from_le_bytes([x[0], x[1]]) as usize;
                        if cc < NCELLS {
                            pos.cells[cc] = colour;
                        }
                    }
                }
                if tag == REC_ASSUME {
                    c.assumptions += 1;
                    anchors.push(pos);
                    tree_of.push(1);
                    c.ref_count.push(0);
                    c.anchor_bytes.push(0);
                } else {
                    let len = read_exact(&mut r, 4, &mut at)?;
                    let len = u32::from_le_bytes([len[0], len[1], len[2], len[3]]) as usize;
                    if len as u64 > MAX_BODY as u64 {
                        return Err(format!("record {record}: body of {len} bytes"));
                    }
                    let body = read_exact(&mut r, len, &mut at)?;
                    c.segments += 1;
                    let mut w = Walk { c: &mut c, anchors: &anchors, tree_of: &tree_of, record };
                    let (t, l) = match w.item(&body, 0, &pos, 0) {
                        Ok((o, t, l)) => {
                            if o != len {
                                c.errors.push(format!("record {record}: {} bytes after the body's item", len - o));
                            }
                            (t, l)
                        }
                        Err((o, why)) => {
                            c.errors.push(format!("record {record} offset {o}: {why:?}"));
                            (1, 1)
                        }
                    };
                    c.tree_stored = c.tree_stored.saturating_add(l);
                    anchors.push(pos);
                    tree_of.push(t);
                    c.ref_count.push(0);
                    c.anchor_bytes.push(len as u64);
                }
            }
            REC_META => {
                let len = read_exact(&mut r, 4, &mut at)?;
                let len = u32::from_le_bytes([len[0], len[1], len[2], len[3]]) as usize;
                read_exact(&mut r, len, &mut at)?;
                c.meta_bytes += len as u64 + 5;
            }
            REC_END => {
                read_exact(&mut r, 8, &mut at)?;
                break;
            }
            t => return Err(format!("record {record}: unknown tag {t:#04x}")),
        }
        record += 1;
    }
    c.bytes = at;
    c.tree = tree_of.last().copied().unwrap_or(0);
    c.tree_log2 = if c.tree == u128::MAX { 128.0 } else { (c.tree as f64).log2() };
    c.seconds = t0.elapsed().as_secs_f64();
    Ok(c)
}

impl Census {
    /// Anchors no REF names (the last one, the root, excluded): count and body bytes.
    pub fn unreferenced(&self) -> (u64, u64) {
        let n = self.ref_count.len().saturating_sub(1);
        let mut k = 0;
        let mut b = 0;
        for i in 0..n {
            if self.ref_count[i] == 0 {
                k += 1;
                b += self.anchor_bytes[i];
            }
        }
        (k, b)
    }

    /// The REF sharing factor: the tree with REFs expanded over the trees as stored (1: no sharing).
    pub fn ref_share(&self) -> f64 {
        if self.tree_stored == 0 { 1.0 } else { self.tree as f64 / self.tree_stored as f64 }
    }

    /// The default-covered share of Player 2 replies (what DEF slots save: those replies are not positions).
    pub fn default_covered(&self) -> f64 {
        let replies: u64 = self.replies.iter().sum();
        let def: u64 = self.replies_def.iter().sum();
        def as f64 / replies.max(1) as f64
    }

    /// The report: one block per certificate. `check`: the trusted checker's wall-clock time on this file (`stats`
    /// runs it separately) and the share of the file's bytes it had read when it stopped (1 when it accepted).
    /// Projections come only from that time, never from the census walk.
    pub fn report(&self, name: &str, check: Option<CheckTime>, lean_factors: &[f64]) -> String {
        let mut s = String::new();
        let nodes2: u64 = self.items[2] + self.items[3] + self.items[4];
        let replies: u64 = self.replies.iter().sum();
        let def: u64 = self.replies_def.iter().sum();
        let (unref, unref_b) = self.unreferenced();
        let log2 = |t: u128| if t == u128::MAX { 128.0 } else { (t.max(1) as f64).log2() };
        s += &format!("{name}: {} bytes, {} segments ({} unreferenced, {} bytes), {} assumptions, root {}\n", self.bytes, self.segments, unref, unref_b, self.assumptions, self.root_moves.iter().map(|&m| cell_name(m)).collect::<Vec<_>>().join(" "));
        if self.rules == RULES_PASS {
            s += &format!("  rules 2 (Player 2 may pass): passes answered by the default move {}, by the template {}, explicitly {}\n", self.passes[0], self.passes[1], self.passes[2]);
        }
        s += "  items:";
        for k in 0..8 {
            if self.items[k] > 0 {
                s += &format!(" {} {} ({} B)", KIND_NAMES[k], self.items[k], self.item_bytes[k]);
            }
        }
        s += &format!("; slots DEF {} DEFTO {} DEFREST {} ({} B)\n", self.slot_tags[0], self.slot_tags[1], self.slot_tags[2], self.slot_bytes);
        s += &format!(
            "  positions checked {} (P1 {} / P2 {}); trees: with REFs expanded {} (2^{:.1}), as stored {} (2^{:.1}), REF sharing {:.2}x; REF {} (by symmetry {:?}), refs per anchor {:.2}\n",
            self.checked,
            self.items[0] + self.items[1],
            nodes2,
            if self.tree == u128::MAX { "over 2^128".to_string() } else { self.tree.to_string() },
            self.tree_log2,
            if self.tree_stored == u128::MAX { "over 2^128".to_string() } else { self.tree_stored.to_string() },
            log2(self.tree_stored),
            self.ref_share(),
            self.items[5],
            self.refs_by_sym,
            if self.segments > 1 { self.items[5] as f64 / (self.segments - 1) as f64 } else { 0.0 }
        );
        if nodes2 > 0 {
            s += &format!(
                "  Player 2 nodes: P2 {} / P2D {} / P2T {}; replies per node mean {:.1} min {} max {}; default-covered (DEF slots, not positions) {:.1}% ({} of {}); template instances {}\n",
                self.items[2],
                self.items[3],
                self.items[4],
                replies as f64 / nodes2 as f64,
                self.replies_min,
                self.replies_max,
                100.0 * def as f64 / replies.max(1) as f64,
                def,
                replies,
                self.template_instances
            );
            s += &format!("  explicit slots per node: 0:{} 1:{} 2-3:{} 4-7:{} 8-15:{} 16-63:{} 64+:{}\n", self.explicit_hist[0], self.explicit_hist[1], self.explicit_hist[2], self.explicit_hist[3], self.explicit_hist[4], self.explicit_hist[5], self.explicit_hist[6]);
            s += &format!(
                "  default-less (P2) nodes {}: {} replies, {} plays at them ({:.0} per node)\n",
                self.items[2],
                self.replies[0],
                self.plays_by[1],
                self.plays_by[1] as f64 / self.items[2].max(1) as f64
            );
        }
        s += &format!(
            "  win kinds (five in a row / fifth pair / both): P1WIN items {} / {} / {}; P2D defaults {} / {} / {} (covering {} / {} / {} replies)
",
            self.win_kind[0], self.win_kind[1], self.win_kind[2],
            self.def_kind[0], self.def_kind[1], self.def_kind[2],
            self.def_kind_replies[0], self.def_kind_replies[1], self.def_kind_replies[2]
        );
        s += &format!(
            "  depth max {} mean {:.1}; plays {} (P1 {}, P2 replies {}, P2D replies {}, P2T replies {}, template instances {}), wins tests {}, REF compares {}\n",
            self.max_depth,
            self.depth_sum as f64 / self.depth_n.max(1) as f64,
            self.plays,
            self.plays_by[0],
            self.plays_by[1],
            self.plays_by[2],
            self.plays_by[3],
            self.plays_by[4],
            self.wins_tests,
            self.ref_compares
        );
        if self.holes > 0 {
            s += &format!("  holes {}: {}\n", self.holes, self.hole_sites.join("; "));
        }
        for e in self.errors.iter().take(10) {
            s += &format!("  error: {e}\n");
        }
        s += &format!("  census walk (untrusted; wall-clock, not a checker speed): {:.3} s\n", self.seconds);
        match check {
            Some(ct) if ct.fraction >= 1.0 => {
                let t = ct.seconds;
                s += &format!(
                    "  trusted check (wall-clock): {:.3} s for the whole file, {:.0} positions/s, {:.0} wins tests/s, {:.1} MB/s\n",
                    t,
                    self.checked as f64 / t.max(1e-9),
                    self.wins_tests as f64 / t.max(1e-9),
                    self.bytes as f64 / 1e6 / t.max(1e-9)
                );
                for &f in lean_factors {
                    s += &format!("  projected Lean time at {f}x (from the wall-clock check): {:.1} s\n", t * f);
                }
            }
            Some(ct) => {
                let whole = ct.seconds / ct.fraction.max(1e-9);
                s += &format!(
                    "  trusted check (wall-clock): {:.3} s, stopped after {:.1}% of the bytes; the whole file extrapolated by bytes: {:.1} s\n",
                    ct.seconds,
                    100.0 * ct.fraction,
                    whole
                );
                for &f in lean_factors {
                    s += &format!("  projected Lean time at {f}x (extrapolated from the checked share, wall-clock): {:.1} s\n", whole * f);
                }
            }
            None => s += "  trusted check: no time (it did not run to a verdict); no projection\n",
        }
        s
    }

    /// The counts as JSON (one object).
    pub fn json(&self, name: &str, verdict: &str, check: Option<CheckTime>) -> String {
        let (unref, unref_b) = self.unreferenced();
        let log2 = |t: u128| if t == u128::MAX { 128.0 } else { (t.max(1) as f64).log2() };
        format!(
            "{{\"file\":{:?},\"verdict\":{:?},\"bytes\":{},\"segments\":{},\"unreferenced\":{},\"unreferenced_bytes\":{},\"assumptions\":{},\"items\":{:?},\"item_bytes\":{:?},\"slots\":{:?},\"replies\":{:?},\"replies_def\":{:?},\"replies_explicit\":{:?},\"default_covered\":{:.4},\"explicit_hist\":{:?},\"template_instances\":{},\"checked\":{},\"tree_log2\":{:.3},\"tree_stored_log2\":{:.3},\"ref_share\":{:.4},\"refs_sym\":{},\"refs_by_sym\":{:?},\"max_depth\":{},\"plays\":{},\"plays_by\":{:?},\"wins_tests\":{},\"ref_compares\":{},\"holes\":{},\"errors\":{},\"census_seconds_wall\":{:.4},\"check_seconds_wall\":{},\"check_fraction\":{}}}",
            name,
            verdict,
            self.bytes,
            self.segments,
            unref,
            unref_b,
            self.assumptions,
            self.items,
            self.item_bytes,
            self.slot_tags,
            self.replies,
            self.replies_def,
            self.replies_explicit,
            self.default_covered(),
            self.explicit_hist,
            self.template_instances,
            self.checked,
            self.tree_log2,
            log2(self.tree_stored),
            self.ref_share(),
            self.refs_sym,
            self.refs_by_sym,
            self.max_depth,
            self.plays,
            self.plays_by,
            self.wins_tests,
            self.ref_compares,
            self.holes,
            self.errors.len(),
            self.seconds,
            check.map_or("null".to_string(), |x| format!("{:.4}", x.seconds)),
            check.map_or("null".to_string(), |x| format!("{:.4}", x.fraction))
        )
    }
}

/// The trusted checker's wall-clock time on a file and the share of its bytes read when it stopped (1: accepted).
#[derive(Clone, Copy, Debug)]
pub struct CheckTime {
    pub seconds: f64,
    pub fraction: f64,
}

/// Untrusted helper for tools: the symmetry image of a position (cells mapped by `sym_cell`).
pub fn sym_pos(s: u8, p: &Pos) -> Pos {
    let mut q = p.clone();
    for c in 0..NCELLS as u16 {
        q.cells[sym_cell(s, c) as usize] = p.cells[c as usize];
    }
    q
}
