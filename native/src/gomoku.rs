//! Gomoku mode (`ProveOpts::gomoku`, off by default): threat-space search where no capture can take part in the
//! line, so that Pente is plain free-style Gomoku there (stones are never removed, extra attacker stones never
//! hurt, extra defender stones never help the attacker).
//!
//! * `gate`: the cheap test at an attacker node (no defender capture on the board, at most three defender
//!   captures, no defender four). It reads `kc` and scans the defender's stones once (`find_capture`).
//! * `Tss`: Allis' threat-space search with the dependency rule and the defender answering every defence at once.
//!   The attacker plays fours and threes; after a four the defender's one reply is played; after a three every
//!   cell that stops it (the cost squares: every cell after which no double-four move is left) is filled with a
//!   defender stone at once. A line that reaches a five or a double four (two distinct five cells) is a win in the
//!   real game, under conditions checked at every step on the position with the cost squares filled (which holds
//!   the real position's defender stones and more):
//!   - no defender five is possible (no window of four defender stones and no attacker stone), and at a three no
//!     defender four is possible either (no window of three), so the defender cannot answer with a threat of its
//!     own;
//!   - no capture can happen: the attacker's threats capture nothing, no attacker pair (two attacker stones in a
//!     row with no attacker stone at either end) has a defender stone at one end and an empty cell or a cost
//!     square at the other; at a three, a pair with both ends empty is allowed only if neither of its stones lies
//!     in a window the double four would use (a capture after it leaves both five cells), and every gain square
//!     forms no capturable pair and captures nothing even with one more defender stone;
//!   - the defender has at most three captures (the one capture the last rule allows cannot be its fifth).
//!   Why that suffices: the real position's defender stones are a subset of the filled position's, the attacker
//!   stones are equal, so a real reply on a cost square keeps the real position inside the filled one; a reply
//!   off the cost squares leaves a gain square of the filled position (the defences of the real position are a
//!   subset of the filled one's), which makes a double four; the defender cannot make a five, a four or a capture
//!   that matters at any point.
//! * Local mode (`Tss::local`, bit 4 of `ProveOpts::gomoku`, attacker-node wins only): the gate lets defender
//!   captures on the board through, and an attacker pair the defender could capture is allowed at a step when the
//!   capture is a free move that cannot matter (`risky_ok`): it takes no stone of the step's four windows or of
//!   the windows its gain squares' double fours use, cannot be the defender's fifth capture, and at a three
//!   exposes no stone of those windows and gives the defender no four. Capturing cost squares and forced replies
//!   are played out in the search itself (make_light captures), so they need no rule.
//! * `Tss::solve_zone` also collects the relevance zone: every cell where one more defender stone could change a
//!   check or a count along the line (the line's moves, the windows its fours and gain squares use, the cost
//!   squares, the empty cells of attacker-free windows with two defender stones at a three and with three at a
//!   four or at the end, both ends of every attacker pair with empty ends, the cells that would let a threat or a
//!   gain square capture). A defender move outside the zone and the global counters leaves the line a win, so
//!   df-pn may use it as the defender's list at a quiet node (no continuous-four win after a pass).
//!
//! Proofs that use either are marked uncertified (`dfpn::PROOFS_GOMOKU`) until a brute-force check like
//! tests/zone_capture.rs has run on them.

use crate::board::*;
use crate::eval::move_score_line;
use crate::threat::{FailTable, four_moves};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// Counters over the whole process (the tree runs make a `Dfpn` per job): see `summary`.
pub static COUNTS: [AtomicU64; 20] = [const { AtomicU64::new(0) }; 20];
/// attacker nodes that reached the Gomoku test (not decided by a five or continuous fours)
pub const K_ATT: usize = 0;
/// of those, no capture on the board for either side (the plain "capture-free" condition)
pub const K_NOCAP: usize = 1;
/// of those, the gate held (a search ran)
pub const K_GATE: usize = 2;
/// threat-space wins at attacker nodes, the searches' nodes, microseconds
pub const K_WIN: usize = 3;
pub const K_NODES: usize = 4;
pub const K_US: usize = 5;
/// quiet defender nodes (no continuous-four win after a pass) that reached the test, gate held, zones found,
/// the zone lists' cells (with global counters), nodes, microseconds
pub const K_DEF: usize = 6;
pub const K_DEFGATE: usize = 7;
pub const K_DEFWIN: usize = 8;
pub const K_ZCELLS: usize = 9;
pub const K_DNODES: usize = 10;
pub const K_DUS: usize = 11;
/// gate failures at attacker nodes: a defender capture (or four captures), a defender four
pub const K_GCAP: usize = 12;
pub const K_GFOUR: usize = 13;
/// gate held but a defender three-window rules out threes at the root (fours only)
pub const K_GTHREE: usize = 14;
/// wins at attacker nodes whose line has a three (not a plain continuous-four line)
pub const K_WIN3: usize = 15;
/// local mode (bit 4): attacker nodes where the gate held only because defender captures are allowed, and the
/// wins found at them; risky pairs accepted (captures the defender may make off the line)
pub const K_LGATE: usize = 16;
pub const K_LWIN: usize = 17;
pub const K_RISKY: usize = 18;

#[inline]
pub fn count(k: usize, v: u64) {
    COUNTS[k].fetch_add(v, Relaxed);
}

/// One line of the counters, for the end of a run.
pub fn summary() -> String {
    let c: Vec<u64> = COUNTS.iter().map(|x| x.load(Relaxed)).collect();
    let pct = |a: u64, b: u64| if b == 0 { 0.0 } else { 100.0 * a as f64 / b as f64 };
    format!(
        "gomoku: attacker nodes tested {} (no capture either side {:.1}%, gate held {:.1}%: defender capture {}, defender four {}; fours only {}; held by local mode only {}); wins {} ({} with threes, {} by local mode, {} risky pairs passed), {} nodes, {:.1} s; quiet defender nodes {} (gate {}), zones {} ({:.1} cells each), {} nodes, {:.1} s",
        c[K_ATT],
        pct(c[K_NOCAP], c[K_ATT]),
        pct(c[K_GATE], c[K_ATT]),
        c[K_GCAP],
        c[K_GFOUR],
        c[K_GTHREE],
        c[K_LGATE],
        c[K_WIN],
        c[K_WIN3],
        c[K_LWIN],
        c[K_RISKY],
        c[K_NODES],
        c[K_US] as f64 / 1e6,
        c[K_DEF],
        c[K_DEFGATE],
        c[K_DEFWIN],
        if c[K_DEFWIN] == 0 { 0.0 } else { c[K_ZCELLS] as f64 / c[K_DEFWIN] as f64 },
        c[K_DNODES],
        c[K_DUS] as f64 / 1e6
    )
}

/// The cheap test for the attacker `att` (to move or not): 0 when Gomoku mode may run, 1 when the defender has a
/// capture on the board or four captures, 2 when the defender has a four. `local` (Gomoku mode bit 4): defender
/// captures on the board are allowed (the search checks at every step that they cannot touch its line).
pub fn gate(pos: &Position, att: u8, local: bool) -> u8 {
    let d = 3 - att;
    if pos.kc[d as usize][4] > 0 {
        return 2;
    }
    if pos.captures[d as usize] >= 4 || (!local && pos.find_capture(d).is_some()) {
        return 1;
    }
    0
}

/// No capture for either side right now.
pub fn capture_free(pos: &Position) -> bool {
    pos.find_capture(1).is_none() && pos.find_capture(2).is_none()
}

fn mix64(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

/// Bit set over board cells.
#[derive(Clone, Copy)]
struct Cells([u64; SIZE.div_ceil(64)]);
impl Cells {
    const NONE: Cells = Cells([0; SIZE.div_ceil(64)]);
    #[inline]
    fn has(&self, c: usize) -> bool {
        self.0[c >> 6] >> (c & 63) & 1 != 0
    }
    #[inline]
    fn set(&mut self, c: usize) {
        self.0[c >> 6] |= 1 << (c & 63);
    }
}

/// Threat-space search for the side to move (module docs).
pub struct Tss {
    pub nodes: u64,
    pub limit: u64,
    failed: FailTable,
    /// after a successful `solve_zone`: the relevance zone (cells, any order, no repeats)
    pub zone: Vec<u16>,
    zin: Cells,
    record: bool,
    /// threes as threats (false: fours only)
    pub threes: bool,
    /// threats tried per node, best first by move ordering (0: all)
    pub max_threats: usize,
    /// below the first threat, threes must use a stone of the line (Allis' dependency rule)
    pub dep: bool,
    att: u8,
    /// defender stones placed as cost squares of a three (in some real lines the cell stays empty)
    aug: Cells,
    aug_hash: u64,
    /// the attacker's moves of the current line
    seq: Vec<u16>,
    /// after a successful search: whether its line has a three
    pub last_three: bool,
    threes_used: u32,
    /// local mode (Gomoku mode bit 4, not with zones): an attacker pair the defender can capture is allowed when
    /// the capture cannot touch the line (`risky_ok`)
    pub local: bool,
    /// risky pairs accepted by the current search
    pub risky: u64,
}

impl Tss {
    pub fn new(limit: u64, bits: u32) -> Tss {
        Tss {
            nodes: 0,
            limit,
            failed: FailTable::new(bits),
            zone: Vec::new(),
            zin: Cells::NONE,
            record: false,
            threes: true,
            max_threats: 12,
            dep: true,
            att: 1,
            aug: Cells::NONE,
            aug_hash: 0,
            seq: Vec::new(),
            last_three: false,
            threes_used: 0,
            local: false,
            risky: 0,
        }
    }

    /// Whether the side to move wins by the threat-space search within `depth` threats.
    pub fn solve(&mut self, pos: &mut Position, depth: i32) -> bool {
        self.record = false;
        self.run(pos, depth)
    }

    /// As `solve`, collecting the relevance zone into `zone` (None: no win found).
    pub fn solve_zone(&mut self, pos: &mut Position, depth: i32) -> Option<Vec<u16>> {
        self.record = true;
        self.zone.clear();
        self.zin = Cells::NONE;
        let r = self.run(pos, depth);
        self.record = false;
        if r { Some(self.zone.clone()) } else { None }
    }

    fn run(&mut self, pos: &mut Position, depth: i32) -> bool {
        self.nodes = 0;
        self.risky = 0;
        self.att = pos.to_move;
        self.aug = Cells::NONE;
        // the failure table is shared by the strict and the local search: keep their entries apart
        self.aug_hash = if self.local && !self.record { 0x1F0C_A1 } else { 0 };
        self.seq.clear();
        self.threes_used = 0;
        let r = self.attack(pos, depth);
        self.last_three = r && self.threes_used > 0;
        r
    }

    #[inline]
    fn add(&mut self, c: usize) {
        if !self.zin.has(c) {
            self.zin.set(c);
            self.zone.push(c as u16);
        }
    }

    /// every cell of the windows through c holding exactly `k` attacker stones and no defender stone
    fn add_att_windows(&mut self, pos: &Position, c: usize, k: u8) {
        let t = tables();
        let (a, d) = (self.att as usize, 3 - self.att as usize);
        let (s, e) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        for &w in &t.cell_wins[s..e] {
            let w = w as usize;
            if pos.cnt[a][w] == k && pos.cnt[d][w] == 0 {
                for &x in &t.win_cells[w] {
                    self.add(x as usize);
                }
            }
        }
    }

    /// the empty cells of every window with exactly `k` defender stones and no attacker stone (one more defender
    /// stone there would give the defender a four (k = 2, at a three) or a five (k = 3))
    fn add_def_windows(&mut self, pos: &Position, k: u8) {
        let t = tables();
        let (a, d) = (self.att as usize, 3 - self.att as usize);
        if pos.kc[d][k as usize] == 0 {
            return;
        }
        for w in 0..NWIN {
            if pos.cnt[d][w] == k && pos.cnt[a][w] == 0 {
                for &x in &t.win_cells[w] {
                    if pos.board[x as usize] == EMPTY {
                        self.add(x as usize);
                    }
                }
            }
        }
    }

    /// both ends of every attacker pair whose ends are empty (a defender stone on one would make it capturable)
    fn add_pair_ends(&mut self, pos: &Position) {
        let a = self.att;
        let b = &pos.board;
        for i in 0..pos.n_stones {
            let s = pos.stones[i] as usize;
            if b[s] != a {
                continue;
            }
            for dd in DIRS4 {
                if b[(s as isize + dd) as usize] != a {
                    continue;
                }
                let (f1, f2) = ((s as isize - dd) as usize, (s as isize + 2 * dd) as usize);
                if b[f1] == EMPTY && b[f2] == EMPTY {
                    self.add(f1);
                    self.add(f2);
                }
            }
        }
    }

    /// The cells near an attacker move m (`pos` before it) where one defender stone would let m capture: m X D A
    /// or m D X A with X empty. With `both`, also the two cells of m E E A (a gain square, which must not capture
    /// even with one more defender stone).
    fn add_capture_cells(&mut self, pos: &Position, m: usize, both: bool) {
        let (a, d) = (self.att, 3 - self.att);
        let b = &pos.board;
        for dd in DIRS8 {
            let (c1, c2, c3) = ((m as isize + dd) as usize, (m as isize + 2 * dd) as usize, (m as isize + 3 * dd) as usize);
            if b[c3] != a {
                continue;
            }
            match (b[c1], b[c2]) {
                (EMPTY, x) if x == d => self.add(c1),
                (x, EMPTY) if x == d => self.add(c2),
                (EMPTY, EMPTY) if both => {
                    self.add(c1);
                    self.add(c2);
                }
                _ => {}
            }
        }
    }

    /// Whether the attacker's move m (`pos` before it) captures.
    #[inline]
    fn captures_at(&self, pos: &Position, m: usize) -> bool {
        let (a, d) = (self.att, 3 - self.att);
        let b = &pos.board;
        DIRS8.iter().any(|&dd| b[(m as isize + dd) as usize] == d && b[(m as isize + 2 * dd) as usize] == d && b[(m as isize + 3 * dd) as usize] == a)
    }

    /// The attacker pairs (two attacker stones in a row, no attacker stone at either end, both ends on the board):
    /// false when one could be captured, its ends a defender stone and an empty cell, or two defender stones of
    /// which one is a cost square. A pair with both ends empty is passed to `ee` (false: refuse). In local mode a
    /// pair that could be captured is allowed when `risky_ok` holds for it (`prot`: the cells the step's line
    /// uses, `three`: the step is a three).
    fn pairs_ok(&mut self, pos: &Position, mut ee: impl FnMut(usize, usize) -> bool, prot: &Cells, three: bool) -> bool {
        let (a, d) = (self.att, 3 - self.att);
        let b = &pos.board;
        let local = self.local && !self.record;
        for i in 0..pos.n_stones {
            let s = pos.stones[i] as usize;
            if b[s] != a {
                continue;
            }
            for dd in DIRS4 {
                let s2 = (s as isize + dd) as usize;
                if b[s2] != a {
                    continue;
                }
                let (f1, f2) = ((s as isize - dd) as usize, (s as isize + 2 * dd) as usize);
                let (x1, x2) = (b[f1], b[f2]);
                if x1 == a || x2 == a || x1 == OFF || x2 == OFF {
                    continue;
                }
                // the cells where the defender may capture the pair in some real line (a cost square may be empty)
                let (c1, c2) = match (x1 == d, x2 == d) {
                    (true, true) => (self.aug.has(f2), self.aug.has(f1)),
                    (false, false) => {
                        if !ee(s, s2) {
                            return false;
                        }
                        continue;
                    }
                    (true, false) => (true, false),
                    (false, true) => (false, true),
                };
                if !c1 && !c2 {
                    continue;
                }
                if !local {
                    return false;
                }
                if (c1 && !self.risky_ok(pos, s, s2, f2, prot, three)) || (c2 && !self.risky_ok(pos, s, s2, f1, prot, three)) {
                    return false;
                }
                self.risky += 1;
            }
        }
        true
    }

    /// Local mode: the defender may capture the pair (s, s2) at c as a free move (not a defence). In every real
    /// line where it does, the attacker then makes its five (at a four) or plays a gain square and makes a five
    /// next (at a three), so the capture is harmless when it cannot be the defender's fifth (at a three, two free
    /// moves are left to the defender: this capture and one after the gain square), takes no stone of `prot` (the
    /// windows of the step's fours, or of the double fours its gain squares make), and at a three leaves those
    /// windows' stones uncapturable (no attacker stone of `prot` within two cells of s, s2 or c on a line, where the
    /// capture could expose or flank a pair) and gives the defender no four (no window through s or s2 whose other
    /// attacker stones are none holds four defender stones, the capturing stone included).
    fn risky_ok(&self, pos: &Position, s: usize, s2: usize, c: usize, prot: &Cells, three: bool) -> bool {
        let (a, d) = (self.att as usize, 3 - self.att as usize);
        if prot.has(s) || prot.has(s2) {
            return false;
        }
        let b = &pos.board;
        // the pairs one defender stone at c takes (a cost square counted as a defender stone: at most that many)
        let ncap = DIRS8
            .iter()
            .filter(|&&dd| {
                let ci = c as isize;
                b[(ci + dd) as usize] == a as u8 && b[(ci + 2 * dd) as usize] == a as u8 && b[(ci + 3 * dd) as usize] == d as u8
            })
            .count()
            .max(1);
        // at a four the capture must not be the fifth; at a three the defender has one more free move (a capture of
        // up to two pairs is left room for; three at once is not ruled out)
        if pos.captures[d] as usize + ncap > if three { 2 } else { 4 } {
            return false;
        }
        if !three {
            return true;
        }
        for x in [s, s2, c] {
            for dd in DIRS8 {
                for k in 1..=2isize {
                    let y = (x as isize + k * dd) as usize;
                    if b[y] == a as u8 && y != s && y != s2 && prot.has(y) {
                        return false;
                    }
                }
            }
        }
        let t = tables();
        for x in [s, s2] {
            let (lo, hi) = (t.cw_start[x] as usize, t.cw_start[x + 1] as usize);
            for &w in &t.cell_wins[lo..hi] {
                let w = w as usize;
                let cells = &t.win_cells[w];
                let na = cells.iter().filter(|&&y| y as usize == s || y as usize == s2).count();
                if pos.cnt[a][w] as usize == na && pos.cnt[d][w] as usize + cells.contains(&(c as u16)) as usize >= 4 {
                    return false;
                }
            }
        }
        true
    }

    /// The cells of the windows through m holding four attacker stones and no defender stone.
    fn four_windows(&self, pos: &Position, m: usize) -> Cells {
        let t = tables();
        let (a, d) = (self.att as usize, 3 - self.att as usize);
        let mut z = Cells::NONE;
        let (lo, hi) = (t.cw_start[m] as usize, t.cw_start[m + 1] as usize);
        for &w in &t.cell_wins[lo..hi] {
            let w = w as usize;
            if pos.cnt[a][w] == 4 && pos.cnt[d][w] == 0 {
                for &x in &t.win_cells[w] {
                    z.set(x as usize);
                }
            }
        }
        z
    }

    /// A gain square h (`pos` before it) is safe as the final double four: it captures nothing even with one more
    /// defender stone near it, and the pairs it forms cannot be captured.
    fn finisher_ok(&self, pos: &Position, h: usize) -> bool {
        let (a, d) = (self.att, 3 - self.att);
        let b = &pos.board;
        let hi = h as isize;
        for dd in DIRS8 {
            if b[(hi + 3 * dd) as usize] != a {
                continue;
            }
            let (x1, x2) = (b[(hi + dd) as usize], b[(hi + 2 * dd) as usize]);
            if (x1 == d && (x2 == d || x2 == EMPTY)) || (x1 == EMPTY && x2 == d) {
                return false;
            }
        }
        for dd in DIRS4 {
            let (p1, m1) = (b[(hi + dd) as usize], b[(hi - dd) as usize]);
            // the pair h forms along this line, and its ends
            let ends = if p1 == a && m1 != a {
                if b[(hi + 2 * dd) as usize] == a {
                    continue;
                }
                ((hi - dd) as usize, (hi + 2 * dd) as usize)
            } else if m1 == a && p1 != a {
                if b[(hi - 2 * dd) as usize] == a {
                    continue;
                }
                ((hi - 2 * dd) as usize, (hi + dd) as usize)
            } else {
                continue;
            };
            let (e1, e2) = (b[ends.0], b[ends.1]);
            if e1 == OFF || e2 == OFF {
                continue;
            }
            if e1 == d && e2 == d && !self.aug.has(ends.0) && !self.aug.has(ends.1) {
                continue;
            }
            return false;
        }
        true
    }

    /// The other empty cells of the windows through h holding three attacker stones and no defender stone (the five
    /// cells h would make), skipping windows through `block`; distinct, at most `cap`.
    fn new_fives(pos: &Position, a: u8, h: usize, block: usize, out: &mut Vec<u16>) {
        let t = tables();
        let (ca, cd) = (&pos.cnt[a as usize], &pos.cnt[3 - a as usize]);
        let (s, e) = (t.cw_start[h] as usize, t.cw_start[h + 1] as usize);
        for &w in &t.cell_wins[s..e] {
            let w = w as usize;
            if ca[w] != 3 || cd[w] != 0 {
                continue;
            }
            let cells = &t.win_cells[w];
            if block != usize::MAX && cells.contains(&(block as u16)) {
                continue;
            }
            for &x in cells {
                let x = x as usize;
                if x != h && pos.board[x] == EMPTY && x != block && !out.contains(&(x as u16)) {
                    out.push(x as u16);
                }
            }
        }
    }

    /// Gain squares after the attacker's move m (`pos` after it): empty cells of attacker windows through m with
    /// three attacker stones that would make two distinct five cells.
    fn gains(&self, pos: &Position, m: usize) -> Vec<u16> {
        let t = tables();
        let (a, d) = (self.att as usize, 3 - self.att as usize);
        let mut hs: Vec<u16> = Vec::with_capacity(8);
        let (s, e) = (t.cw_start[m] as usize, t.cw_start[m + 1] as usize);
        for &w in &t.cell_wins[s..e] {
            let w = w as usize;
            if pos.cnt[a][w] == 3 && pos.cnt[d][w] == 0 {
                for &x in &t.win_cells[w] {
                    if pos.board[x as usize] == EMPTY && !hs.contains(&x) {
                        hs.push(x);
                    }
                }
            }
        }
        let mut f = Vec::with_capacity(4);
        hs.retain(|&h| {
            f.clear();
            Self::new_fives(pos, self.att, h as usize, usize::MAX, &mut f);
            f.len() >= 2
        });
        hs
    }

    /// The defences against gain squares `hs` (`pos` after the three): empty cells after which no gain square makes
    /// two five cells.
    fn defences(&self, pos: &Position, hs: &[u16]) -> Vec<u16> {
        let mut cand: Vec<u16> = hs.to_vec();
        let mut f = Vec::with_capacity(4);
        for &h in hs {
            f.clear();
            Self::new_fives(pos, self.att, h as usize, usize::MAX, &mut f);
            for &x in &f {
                if !cand.contains(&x) {
                    cand.push(x);
                }
            }
            // the empty cells of h's windows that make the fives: a stone there blocks a window
            let t = tables();
            let (a, d) = (self.att as usize, 3 - self.att as usize);
            let (s, e) = (t.cw_start[h as usize] as usize, t.cw_start[h as usize + 1] as usize);
            for &w in &t.cell_wins[s..e] {
                let w = w as usize;
                if pos.cnt[a][w] == 3 && pos.cnt[d][w] == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY && !cand.contains(&x) {
                            cand.push(x);
                        }
                    }
                }
            }
        }
        cand.sort_unstable();
        cand.retain(|&e| {
            hs.iter().all(|&h| {
                if h == e {
                    return true;
                }
                f.clear();
                Self::new_fives(pos, self.att, h as usize, e as usize, &mut f);
                f.len() < 2
            })
        });
        cand
    }

    fn attack(&mut self, pos: &mut Position, depth: i32) -> bool {
        self.nodes += 1;
        if self.nodes > self.limit || pos.winner != 0 {
            return false;
        }
        let (a, d) = (self.att, 3 - self.att);
        debug_assert_eq!(pos.to_move, a);
        if pos.kc[a as usize][4] > 0 {
            if self.record {
                let mut v = Vec::with_capacity(4);
                pos.five_cells(a, &mut v);
                self.add(v[0] as usize);
            }
            return true;
        }
        if pos.kc[d as usize][4] > 0 || depth <= 0 {
            return false;
        }
        let key = mix64(pos.keys[0] ^ self.aug_hash ^ (depth as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        if self.failed.contains(key) {
            return false;
        }
        // threes: the defender must have no four to answer with once the three is on the board (checked after it,
        // in `step`: the three may block a window of three defender stones itself)
        let threes = self.threes && pos.kc[d as usize][3] <= 1;
        let t = tables();
        let mut mv: Vec<u16> = Vec::with_capacity(32);
        four_moves(pos, a, &mut mv);
        let nf = mv.len();
        if threes {
            // empty cells of attacker-free windows with two attacker stones (they make three); below the first
            // threat, windows through a stone of the line only
            let (ca, cd) = (&pos.cnt[a as usize], &pos.cnt[d as usize]);
            let mut seen = Cells::NONE;
            for &c in &mv {
                seen.set(c as usize);
            }
            let from: Vec<u16> = if self.dep && !self.seq.is_empty() {
                self.seq.clone()
            } else {
                (0..pos.n_stones).map(|i| pos.stones[i]).filter(|&s| pos.board[s as usize] == a).collect()
            };
            for s in from {
                let s = s as usize;
                let (x, y) = (t.cw_start[s] as usize, t.cw_start[s + 1] as usize);
                for &w in &t.cell_wins[x..y] {
                    let w = w as usize;
                    if ca[w] == 2 && cd[w] == 0 {
                        for &c in &t.win_cells[w] {
                            if pos.board[c as usize] == EMPTY && !seen.has(c as usize) {
                                seen.set(c as usize);
                                mv.push(c);
                            }
                        }
                    }
                }
            }
        }
        // ties broken by cell, not by orientation (as in the VCF): the line found depends on the position alone
        let mut ms: Vec<(u16, f64, bool)> = mv
            .iter()
            .enumerate()
            .filter(|&(_, &c)| pos.board[c as usize] == EMPTY)
            .map(|(i, &c)| {
                let c = c as usize;
                (c as u16, move_score_line(pos, c, a, pos.line_fresh(a, c)) - c as f64 * 1e-6, i < nf)
            })
            .collect();
        ms.sort_by(|x, y| y.1.partial_cmp(&x.1).unwrap());
        let mut tried = 0usize;
        for (m, _, four) in ms {
            if self.max_threats > 0 && tried >= self.max_threats {
                break;
            }
            let m = m as usize;
            if self.captures_at(pos, m) {
                continue;
            }
            pos.make_light(m);
            self.seq.push(m as u16);
            let r = self.step(pos, m, depth, four, threes, &mut tried);
            self.seq.pop();
            pos.undo_light();
            if r {
                if self.record {
                    self.add_capture_cells(pos, m, false);
                    // one more defender stone in a window of three would be a defender four here
                    self.add_def_windows(pos, 3);
                }
                return true;
            }
            if self.nodes > self.limit {
                return false;
            }
        }
        self.failed.insert(key);
        false
    }

    /// The attacker has played m (`pos` after it): the defender's side of the step. `tried` counts real threats.
    fn step(&mut self, pos: &mut Position, m: usize, depth: i32, four: bool, threes: bool, tried: &mut usize) -> bool {
        let (a, d) = (self.att, 3 - self.att);
        if pos.winner == a {
            *tried += 1;
            if self.record {
                self.add(m);
            }
            return true;
        }
        let mut f: Vec<u16> = Vec::with_capacity(4);
        if four {
            pos.five_cells(a, &mut f);
        }
        let prot = if f.is_empty() || !self.local || self.record { Cells::NONE } else { self.four_windows(pos, m) };
        if f.len() >= 2 {
            // a double four: the defender has one move, no five (no defender four before m), and no capture
            *tried += 1;
            if !self.pairs_ok(pos, |_, _| true, &prot, false) {
                return false;
            }
            if self.record {
                self.record_four(pos, m);
            }
            return true;
        }
        if f.len() == 1 {
            *tried += 1;
            if !self.pairs_ok(pos, |_, _| true, &prot, false) {
                return false;
            }
            // the defender's forced reply (in every real line that does not lose at once)
            let fc = f[0] as usize;
            pos.make_light(fc);
            let r = self.attack(pos, depth - 1);
            pos.undo_light();
            if r && self.record {
                self.record_four(pos, m);
            }
            return r;
        }
        if !threes || pos.kc[d as usize][3] > 0 {
            return false;
        }
        let hs = self.gains(pos, m);
        if hs.is_empty() {
            return false;
        }
        *tried += 1;
        // the windows the double fours would use: a pair with empty ends may not have a stone in them
        let t = tables();
        let mut fw = Cells::NONE;
        {
            let (ca, cd) = (&pos.cnt[a as usize], &pos.cnt[d as usize]);
            for &h in &hs {
                let h = h as usize;
                let (x, y) = (t.cw_start[h] as usize, t.cw_start[h + 1] as usize);
                for &w in &t.cell_wins[x..y] {
                    let w = w as usize;
                    if ca[w] == 3 && cd[w] == 0 {
                        for &c in &t.win_cells[w] {
                            fw.set(c as usize);
                        }
                    }
                }
            }
        }
        if !self.pairs_ok(pos, |s, s2| !fw.has(s) && !fw.has(s2), &fw, true) {
            return false;
        }
        if !hs.iter().all(|&h| self.finisher_ok(pos, h as usize)) {
            return false;
        }
        let cost = self.defences(pos, &hs);
        let r = if cost.is_empty() {
            true
        } else {
            // every defence at once (the defender's turn: stones placed with the side flipped back between them)
            for (i, &e) in cost.iter().enumerate() {
                if i > 0 {
                    crate::threat::flip_side(pos);
                }
                pos.make_light(e as usize);
                self.aug.set(e as usize);
                self.aug_hash ^= mix64(e as u64 + 0x5151);
            }
            let r = self.attack(pos, depth - 1);
            for (i, &e) in cost.iter().enumerate().rev() {
                pos.undo_light();
                self.aug.0[e as usize >> 6] &= !(1 << (e & 63));
                self.aug_hash ^= mix64(e as u64 + 0x5151);
                if i > 0 {
                    crate::threat::flip_side(pos);
                }
            }
            r
        };
        if r {
            self.threes_used += 1;
            if self.record {
                self.add(m);
                self.add_att_windows(pos, m, 3);
                for &h in &hs {
                    let h = h as usize;
                    self.add(h);
                    self.add_att_windows(pos, h, 3);
                    self.add_capture_cells(pos, h, true);
                }
                for &e in &cost {
                    self.add(e as usize);
                }
                self.add_def_windows(pos, 2);
                self.add_pair_ends(pos);
            }
        }
        r
    }

    /// Zone cells of a four or a double four m (`pos` after it).
    fn record_four(&mut self, pos: &Position, m: usize) {
        self.add(m);
        self.add_att_windows(pos, m, 4);
        self.add_def_windows(pos, 3);
        self.add_pair_ends(pos);
    }
}
