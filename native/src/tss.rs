//! Threat-space search (Allis' dependency-based search) extended with captures: a fast test for a winning threat
//! sequence of the side to move (the attacker).
//!
//! * The attacker's threats: fours (and, with four captures, capture threats), which the defender must answer at
//!   once; and threes, moves after which the attacker has a gain square (a move making two five cells: an open
//!   four or a double four).
//! * A four gets every answer (`threat::threat_answers`: the five cells, the attacker's capture cells with four
//!   captures, every capture of the defender), as in VCF.
//! * A three is answered as in Allis' search: the defender occupies all its cost squares at once (the cells each of
//!   which stops every gain square of the three; when no single cell does, each relevant cell is tried on its own).
//!   Captures are defences too: every defender capture that takes a stone of the three is tried on its own. With
//!   `counter`, the defender may also first play a four of its own (or, with four captures, a capture threat),
//!   which the attacker must answer, and then answer the three.
//! * Dependency: below the root, the attacker's threes must use a window through one of its last two threat
//!   moves (its fours and captures may be anywhere).
//!
//! Not a proof (the defender's answers to a three are a model, not every move): dfpn.rs uses a found line only as a
//! candidate, which its pre-check proves with df-pn's own sound move lists or uses as move ordering.
//!
//! No heap allocation per node: cell lists come from a pool of buffers kept by the solver.

use crate::board::*;
use crate::threat::{FailTable, capture_threat_moves, flip_side, four_moves, has_threat, threat_answers};

const NOM: u16 = u16::MAX;
/// window weights by attacker stones (none of the defender's) for candidate ordering
const WT: [i32; 6] = [0, 1, 6, 40, 2000, 0];

#[inline]
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

/// A small set of board cells (a bitmap over the padded board).
#[derive(Clone, Copy)]
struct CellSet([u64; SIZE.div_ceil(64)]);
impl CellSet {
    #[inline]
    fn new() -> CellSet {
        CellSet([0; SIZE.div_ceil(64)])
    }
    #[inline]
    fn insert(&mut self, c: usize) -> bool {
        let (i, b) = (c >> 6, 1u64 << (c & 63));
        let new = self.0[i] & b == 0;
        self.0[i] |= b;
        new
    }
    #[inline]
    fn has(&self, c: usize) -> bool {
        self.0[c >> 6] & (1u64 << (c & 63)) != 0
    }
}

/// A gain square of a three: the cell and the five cells playing it would make (at least two).
#[derive(Clone, Copy)]
struct Gain {
    g: u16,
    fives: [u16; 8],
    nf: u8,
}

#[derive(Default, Clone, Debug)]
pub struct TssStats {
    pub calls: u64,
    pub found: u64,
    pub nodes: u64,
}

pub struct Tss {
    /// nodes of the last `solve`, and its limit
    pub nodes: u64,
    pub limit: u64,
    /// most attacker moves in a line
    pub max_depth: i32,
    /// threat moves tried at an attacker node, best first (twice this at the root)
    pub width: usize,
    /// nested defender counter-fours allowed against one three (0: none)
    pub counter: u8,
    /// below the root, fours and captures must also depend on the last two threat moves (else they may be anywhere)
    pub dep_all: bool,
    failed: FailTable,
    pub stats: TssStats,
    /// spare cell buffers and sort-key buffers (no allocation per node)
    pool: Vec<Vec<u16>>,
    kpool: Vec<Vec<u32>>,
}

impl Tss {
    pub fn new(bits: u32) -> Tss {
        Tss {
            nodes: 0,
            limit: 2000,
            max_depth: 8,
            width: 12,
            counter: 2,
            dep_all: false,
            failed: FailTable::new(bits),
            stats: TssStats::default(),
            pool: Vec::new(),
            kpool: Vec::new(),
        }
    }

    #[inline]
    fn take(&mut self) -> Vec<u16> {
        let mut v = self.pool.pop().unwrap_or_else(|| Vec::with_capacity(64));
        v.clear();
        v
    }
    #[inline]
    fn give(&mut self, v: Vec<u16>) {
        self.pool.push(v);
    }

    /// Winning first moves for the side to move (at most `max`, in the order tried). Empty: none found within
    /// the node limit.
    pub fn solve(&mut self, pos: &mut Position, max: usize) -> Vec<u16> {
        self.nodes = 0;
        self.stats.calls += 1;
        let mut out = Vec::new();
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.winner != 0 {
            return out;
        }
        if let Some(w) = pos.winning_move(me) {
            out.push(w as u16);
            self.stats.found += 1;
            return out;
        }
        if pos.n4(opp) > 0 || (pos.captures[opp as usize] >= 4 && pos.find_capture(opp).is_some()) {
            return out;
        }
        let cands = self.candidates(pos, [NOM, NOM], self.width * 2);
        self.search_roots(pos, &cands, max, &mut out);
        self.give(cands);
        self.stats.nodes += self.nodes;
        self.stats.found += !out.is_empty() as u64;
        out
    }

    /// As `solve`, with the first moves given (in order; df-pn's moves that threaten to win by continuous fours,
    /// which every three and four of a threat line is).
    pub fn solve_from(&mut self, pos: &mut Position, roots: &[u16], max: usize) -> Vec<u16> {
        self.nodes = 0;
        self.stats.calls += 1;
        let mut out = Vec::new();
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.winner != 0 || roots.is_empty() {
            return out;
        }
        if pos.n4(opp) > 0 || (pos.captures[opp as usize] >= 4 && pos.find_capture(opp).is_some()) {
            return out;
        }
        self.search_roots(pos, roots, max, &mut out);
        self.stats.nodes += self.nodes;
        self.stats.found += !out.is_empty() as u64;
        out
    }

    fn search_roots(&mut self, pos: &mut Position, cands: &[u16], max: usize, out: &mut Vec<u16>) {
        for &m in cands {
            pos.make_light(m as usize);
            let ok = self.defend(pos, self.max_depth - 1, m, NOM, self.counter);
            pos.undo_light();
            if ok {
                out.push(m);
                if out.len() >= max {
                    break;
                }
            }
            if self.nodes > self.limit {
                break;
            }
        }
    }

    /// Threat moves of the side to move: its fours and captures anywhere (with four captures also its capture
    /// threats), and the empty cells of windows holding two or more of its stones and none of the other's —
    /// through `last` (the dependency rule), or anywhere when `last` is empty. Best `max` by a window score
    /// (fours always kept). A pooled buffer: give it back.
    fn candidates(&mut self, pos: &Position, last: [u16; 2], max: usize) -> Vec<u16> {
        let t = tables();
        let me = pos.to_move;
        let (cm, co) = (&pos.cnt[me as usize], &pos.cnt[3 - me as usize]);
        let mut seen = CellSet::new();
        let mut bonus = CellSet::new();
        let mut c = self.take();
        let mut extra = self.take();
        // `dep_all`: below the root fours and captures must use the last moves' windows too (captures still count
        // from three captures, where they near a capture win)
        let global = !self.dep_all || last[0] == NOM;
        if global {
            four_moves(pos, me, &mut extra);
        }
        let nfours = extra.len();
        if global || pos.captures[me as usize] >= 3 {
            pos.capture_moves(me, &mut extra);
        }
        if pos.captures[me as usize] >= 4 {
            capture_threat_moves(pos, me, &mut extra);
        }
        // captures and capture threats get a bonus (a capture can open lines; neither shows in the window score)
        for (i, &x) in extra.iter().enumerate() {
            if seen.insert(x as usize) {
                c.push(x);
                if i >= nfours {
                    bonus.insert(x as usize);
                }
            }
        }
        self.give(extra);
        let add_window = |w: usize, c: &mut Vec<u16>, seen: &mut CellSet| {
            for &x in &t.win_cells[w] {
                if pos.board[x as usize] == EMPTY && seen.insert(x as usize) {
                    c.push(x);
                }
            }
        };
        if last[0] == NOM {
            for w in 0..NWIN {
                if cm[w] >= 2 && co[w] == 0 {
                    add_window(w, &mut c, &mut seen);
                }
            }
        } else {
            for &s in last.iter().filter(|&&s| s != NOM) {
                let s = s as usize;
                for &w in &t.cell_wins[t.cw_start[s] as usize..t.cw_start[s + 1] as usize] {
                    let w = w as usize;
                    if cm[w] >= 2 && co[w] == 0 {
                        add_window(w, &mut c, &mut seen);
                    }
                }
            }
        }
        // sort keys: score (high first) in the high half, then the lower cell first
        let mut keys = self.kpool.pop().unwrap_or_default();
        keys.clear();
        for &x in &c {
            let xu = x as usize;
            if !pos.is_legal(xu) {
                continue;
            }
            let mut s = 0;
            for &w in &t.cell_wins[t.cw_start[xu] as usize..t.cw_start[xu + 1] as usize] {
                let w = w as usize;
                if co[w] == 0 {
                    s += WT[cm[w] as usize];
                }
            }
            if bonus.has(xu) {
                s += 50;
            }
            keys.push(((s.min(0xffff) as u32) << 16) | (0xffff - x as u32));
        }
        keys.sort_unstable_by(|a, b| b.cmp(a));
        let nfour = keys.iter().take_while(|&&k| (k >> 16) as i32 >= WT[4]).count();
        keys.truncate(max.max(nfour));
        c.clear();
        c.extend(keys.iter().map(|&k| (0xffff - (k & 0xffff)) as u16));
        self.kpool.push(keys);
        c
    }

    /// Attacker to move (`last`: its last two threat moves). Whether a threat sequence wins.
    fn attack(&mut self, pos: &mut Position, depth: i32, last: [u16; 2]) -> bool {
        self.nodes += 1;
        if self.nodes > self.limit {
            return false;
        }
        if pos.winner != 0 {
            return false;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.winning_move(me).is_some() {
            return true;
        }
        // the defender threatens to win at once: not a position to go on threatening from
        if depth <= 0 || pos.n4(opp) > 0 || (pos.captures[opp as usize] >= 4 && pos.find_capture(opp).is_some()) {
            return false;
        }
        let key = mix(pos.keys[0] ^ mix(((last[0] as u64) << 16 | last[1] as u64) ^ ((depth as u64) << 40)));
        if self.failed.contains(key) {
            return false;
        }
        let cands = self.candidates(pos, last, self.width);
        let mut won = false;
        for &m in &cands {
            pos.make_light(m as usize);
            let ok = self.defend(pos, depth - 1, m, last[0], self.counter);
            pos.undo_light();
            if ok || self.nodes > self.limit {
                won = ok;
                break;
            }
        }
        self.give(cands);
        if won {
            return true;
        }
        if self.nodes <= self.limit {
            self.failed.insert(key);
        }
        false
    }

    /// The defender's every answer to a four (or capture-win threat): whether the attacker wins after each.
    fn all_answers(&mut self, pos: &mut Position, depth: i32, last: [u16; 2]) -> bool {
        let mut ans = self.take();
        threat_answers(pos, true, &mut ans);
        let mut ok = true;
        for &r in &ans {
            pos.make_light(r as usize);
            ok = self.attack(pos, depth, last);
            pos.undo_light();
            if !ok {
                break;
            }
        }
        self.give(ans);
        ok
    }

    /// Defender to move after the attacker's threat move `m` (`prev`: the attacker's threat move before it).
    /// Whether the attacker wins against every answer of the model.
    fn defend(&mut self, pos: &mut Position, depth: i32, m: u16, prev: u16, counter: u8) -> bool {
        if pos.winner != 0 {
            // the attacker's move won
            return pos.winner != pos.to_move;
        }
        let def = pos.to_move;
        let att = 3 - def;
        if pos.winning_move(def).is_some() {
            return false;
        }
        let last = [m, prev];
        if has_threat(pos, att, true) {
            // a four (or a capture-win threat): every answer
            return self.all_answers(pos, depth, last);
        }
        // a three: the gain squares from the attacker's 3-windows through m
        let t = tables();
        let (ca, cd) = (&pos.cnt[att as usize], &pos.cnt[def as usize]);
        let mut gains: [Gain; 8] = [Gain { g: 0, fives: [0; 8], nf: 0 }; 8];
        let mut ng = 0;
        let mut tried = CellSet::new();
        // attacker stones of the windows the gain squares use (a capture of one is a defence)
        let mut stones = CellSet::new();
        let mu = m as usize;
        for &w in &t.cell_wins[t.cw_start[mu] as usize..t.cw_start[mu + 1] as usize] {
            let w = w as usize;
            if ca[w] != 3 || cd[w] != 0 {
                continue;
            }
            for &g in &t.win_cells[w] {
                let gu = g as usize;
                if pos.board[gu] != EMPTY || !tried.insert(gu) || ng == gains.len() {
                    continue;
                }
                let mut gn = Gain { g, fives: [0; 8], nf: 0 };
                for &w2 in &t.cell_wins[t.cw_start[gu] as usize..t.cw_start[gu + 1] as usize] {
                    let w2 = w2 as usize;
                    if ca[w2] != 3 || cd[w2] != 0 {
                        continue;
                    }
                    for &e in &t.win_cells[w2] {
                        if e != g && pos.board[e as usize] == EMPTY && (gn.nf as usize) < gn.fives.len() && !gn.fives[..gn.nf as usize].contains(&e) {
                            gn.fives[gn.nf as usize] = e;
                            gn.nf += 1;
                        }
                    }
                }
                if gn.nf >= 2 {
                    for &w2 in &t.cell_wins[t.cw_start[gu] as usize..t.cw_start[gu + 1] as usize] {
                        let w2 = w2 as usize;
                        if ca[w2] == 3 && cd[w2] == 0 {
                            for &s in &t.win_cells[w2] {
                                if pos.board[s as usize] == att {
                                    stones.insert(s as usize);
                                }
                            }
                        }
                    }
                    gains[ng] = gn;
                    ng += 1;
                }
            }
        }
        if ng == 0 {
            // not a threat
            return false;
        }
        let gains = &gains[..ng];
        // the cells that matter (gain squares and their five cells), and the cost squares: those that stop every
        // gain square on their own
        let mut u = self.take();
        let mut us = CellSet::new();
        for gn in gains {
            if us.insert(gn.g as usize) {
                u.push(gn.g);
            }
            for &e in &gn.fives[..gn.nf as usize] {
                if us.insert(e as usize) {
                    u.push(e);
                }
            }
        }
        let mut cost = self.take();
        cost.extend(u.iter().copied().filter(|&x| gains.iter().all(|gn| gn.g == x || gn.fives[..gn.nf as usize].iter().filter(|&&e| e != x).count() < 2)));
        let ok = self.answer_three(pos, depth, last, &u, &cost, &stones, counter);
        self.give(cost);
        self.give(u);
        ok
    }

    /// The defences of a three (see `defend`): captures of its stones, its cost squares at once (or each relevant
    /// cell), and the defender's counter-fours.
    #[allow(clippy::too_many_arguments)]
    fn answer_three(&mut self, pos: &mut Position, depth: i32, last: [u16; 2], u: &[u16], cost: &[u16], stones: &CellSet, counter: u8) -> bool {
        let def = pos.to_move;
        let att = 3 - def;
        // captures of a stone of the three, each on its own
        let mut caps = self.take();
        pos.capture_moves(def, &mut caps);
        let mut ok = true;
        for &c in &caps {
            if cost.contains(&c) {
                continue;
            }
            let cu = c as usize;
            let takes = DIRS8.iter().any(|&d| {
                let (c1, c2, c3) = ((cu as isize + d) as usize, (cu as isize + 2 * d) as usize, (cu as isize + 3 * d) as usize);
                pos.board[c1] == att && pos.board[c2] == att && pos.board[c3] == def && (stones.has(c1) || stones.has(c2))
            });
            if !takes {
                continue;
            }
            pos.make_light(cu);
            ok = self.attack(pos, depth, last);
            pos.undo_light();
            if !ok {
                break;
            }
        }
        self.give(caps);
        if !ok {
            return false;
        }
        if !cost.is_empty() {
            // Allis: the defender takes every cost square at once (passing the move back between its stones)
            for (i, &x) in cost.iter().enumerate() {
                if i > 0 {
                    flip_side(pos);
                }
                pos.make_light(x as usize);
            }
            let ok = self.attack(pos, depth, last);
            for i in (0..cost.len()).rev() {
                pos.undo_light();
                if i > 0 {
                    flip_side(pos);
                }
            }
            if !ok {
                return false;
            }
        } else {
            // no single cell stops it (a double three, say): each relevant cell on its own
            for &x in u {
                pos.make_light(x as usize);
                let ok = self.attack(pos, depth, last);
                pos.undo_light();
                if !ok || self.nodes > self.limit {
                    return false;
                }
            }
        }
        if counter > 0 {
            // the defender's own fours (and capture threats with four captures) first: the attacker answers, then
            // the three must still stand
            let mut fours = self.take();
            four_moves(pos, def, &mut fours);
            if pos.captures[def as usize] >= 4 {
                capture_threat_moves(pos, def, &mut fours);
            }
            let mut ok = true;
            for &f in &fours {
                pos.make_light(f as usize);
                ok = if pos.winner != 0 {
                    pos.winner == att
                } else if pos.winning_move(att).is_some() {
                    true
                } else {
                    let mut ans = self.take();
                    threat_answers(pos, true, &mut ans);
                    let mut any = false;
                    for &r in &ans {
                        pos.make_light(r as usize);
                        let ok = self.defend(pos, depth, last[0], last[1], counter - 1);
                        pos.undo_light();
                        if ok {
                            any = true;
                            break;
                        }
                    }
                    self.give(ans);
                    any
                };
                pos.undo_light();
                if !ok || self.nodes > self.limit {
                    ok = false;
                    break;
                }
            }
            self.give(fours);
            return ok;
        }
        true
    }
}
