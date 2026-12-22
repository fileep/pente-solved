//! Principal-variation alpha-beta with iterative deepening, a lock-free transposition table shared by threads
//! (lazy SMP), symmetric de-duplication at the root, forced-reply extensions, late-move reductions, killer and
//! history ordering, and a four-threat quiescence search.

use crate::board::*;
use crate::eval::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

pub const WIN: i32 = 1_000_000;
pub const WIN_BOUND: i32 = WIN - 2000;
pub const INF: i32 = WIN + 1;
pub const MAXPLY: usize = 128;
const EXACT: u8 = 1;
const LOWER: u8 = 2;
const UPPER: u8 = 3;

/// Lock-free transposition table: each slot is (key ^ data, data), so a torn write is detected as a miss.
pub struct Tt {
    slots: Vec<AtomicU64>,
    mask: usize,
}
impl Tt {
    pub fn new(bits: u32) -> Tt {
        let n = 1usize << bits;
        Tt { slots: (0..2 * n).map(|_| AtomicU64::new(0)).collect(), mask: n - 1 }
    }
    pub fn clear(&self) {
        for s in &self.slots {
            s.store(0, Ordering::Relaxed);
        }
    }
    #[inline]
    fn probe(&self, key: u64) -> Option<(i32, u16, i8, u8)> {
        let i = (key as usize & self.mask) * 2;
        let k = self.slots[i].load(Ordering::Relaxed);
        let d = self.slots[i + 1].load(Ordering::Relaxed);
        if k ^ d != key || d == 0 {
            return None;
        }
        Some(((d >> 32) as u32 as i32, (d >> 16) as u16, (d >> 8) as u8 as i8, d as u8))
    }
    #[inline]
    fn store(&self, key: u64, score: i32, mv: u16, depth: i8, flag: u8) {
        let i = (key as usize & self.mask) * 2;
        let d = ((score as u32 as u64) << 32) | ((mv as u64) << 16) | ((depth as u8 as u64) << 8) | flag as u64;
        // keep a deeper entry of the same position unless this one is exact
        let ok = self.slots[i].load(Ordering::Relaxed);
        let od = self.slots[i + 1].load(Ordering::Relaxed);
        if ok ^ od == key && od != 0 && ((od >> 8) as u8 as i8) > depth && flag != EXACT {
            return;
        }
        self.slots[i].store(key ^ d, Ordering::Relaxed);
        self.slots[i + 1].store(d, Ordering::Relaxed);
    }
}

#[derive(Clone, Debug)]
pub struct Opts {
    pub max_depth: i32,
    pub max_nodes: u64,
    pub time_ms: u64,
    pub beam: usize,
    pub min_beam: usize,
    pub root_beam: usize,
    pub multi_pv: usize,
    pub q_max: i32,
    pub all_moves: bool,
    /// candidate moves: empty cells within this Chebyshev distance of a stone (1, 2 or 3)
    pub radius: usize,
    /// late-move reductions
    pub lmr: bool,
    pub threads: usize,
}
impl Default for Opts {
    fn default() -> Self {
        Opts {
            max_depth: 64,
            max_nodes: u64::MAX,
            time_ms: 0,
            beam: 14,
            min_beam: 6,
            root_beam: 0,
            multi_pv: 1,
            q_max: 8,
            all_moves: false,
            radius: 2,
            lmr: true,
            threads: 1,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Line {
    pub mv: usize,
    pub score: i32,
    pub pv: Vec<usize>,
}
#[derive(Clone, Debug, Default)]
pub struct Result {
    pub mv: Option<usize>,
    pub score: i32,
    pub depth: i32,
    pub nodes: u64,
    pub lines: Vec<Line>,
    /// every root move with its last score, best first
    pub all: Vec<(usize, i32)>,
    pub ms: u64,
}

pub struct Searcher {
    pub tt: Arc<Tt>,
    pub w: Weights,
    pub nodes: u64,
    max_nodes: u64,
    deadline: Option<f64>,
    pub stop: Arc<AtomicBool>,
    abort: bool,
    hist: Vec<f64>,
    killers: [[u16; 2]; MAXPLY],
    mbuf: Vec<Vec<u16>>,
    sbuf: Vec<Vec<f64>>,
    beam: usize,
    min_beam: usize,
    q_max: i32,
    radius: usize,
    lmr: bool,
    /// helper threads perturb move ordering so they explore different subtrees
    jitter: u32,
}

impl Searcher {
    pub fn new(tt_bits: u32) -> Searcher {
        Searcher::with_tt(Arc::new(Tt::new(tt_bits)))
    }
    pub fn with_tt(tt: Arc<Tt>) -> Searcher {
        Searcher {
            tt,
            w: builtin_weights(),
            nodes: 0,
            max_nodes: u64::MAX,
            deadline: None,
            stop: Arc::new(AtomicBool::new(false)),
            abort: false,
            hist: vec![0.0; SIZE],
            killers: [[u16::MAX; 2]; MAXPLY],
            mbuf: (0..MAXPLY).map(|_| Vec::with_capacity(MAXMOVES)).collect(),
            sbuf: (0..MAXPLY).map(|_| Vec::with_capacity(MAXMOVES)).collect(),
            beam: 14,
            min_beam: 6,
            q_max: 8,
            radius: 2,
            lmr: true,
            jitter: 0,
        }
    }

    #[inline]
    fn check(&mut self) {
        if self.nodes >= self.max_nodes || self.stop.load(Ordering::Relaxed) {
            self.abort = true;
        } else if let Some(d) = self.deadline {
            if (self.nodes & 4095) == 0 && crate::clock::now_ms() > d {
                self.abort = true;
            }
        }
    }

    /// Candidate moves at `ply` into mbuf[ply], best first, at most `beam`.
    fn gen_moves(&mut self, pos: &Position, ply: usize, beam: usize, tt_move: Option<usize>, sym: usize) -> usize {
        let t = tables();
        let me = pos.to_move;
        let opp = 3 - me;
        let so = &t.sym[sym];
        let mut mv = std::mem::take(&mut self.mbuf[ply]);
        let mut sc = std::mem::take(&mut self.sbuf[ply]);
        mv.clear();
        sc.clear();
        let k = self.killers[ply.min(MAXPLY - 1)];
        let bonus = |c: usize| -> f64 {
            let mut b = 0.0;
            if Some(c) == tt_move {
                b += 1e9;
            }
            if c as u16 == k[0] {
                b += 300.0;
            } else if c as u16 == k[1] {
                b += 200.0;
            }
            b
        };
        if pos.n4(opp) > 0 {
            pos.five_cells(opp, &mut mv);
            pos.capture_moves(me, &mut mv);
            for &c in mv.iter() {
                let c = c as usize;
                sc.push(move_score(pos, c, me) + bonus(c) - so[c] as f64 * 1e-6);
            }
        } else {
            let restrict = pos.move_count == 2 && pos.tournament;
            let near = if restrict { &pos.near[2] } else { &pos.near[self.radius - 1] };
            for &c in &t.onboard {
                let c = c as usize;
                if pos.board[c] != EMPTY || near[c] == 0 {
                    continue;
                }
                if restrict && t.cheb_center[c] < 3 {
                    continue;
                }
                let mut s = move_score(pos, c, me) + bonus(c) + self.hist[c] * 0.01 - so[c] as f64 * 1e-6;
                if self.jitter != 0 {
                    self.jitter ^= self.jitter << 13;
                    self.jitter ^= self.jitter >> 17;
                    self.jitter ^= self.jitter << 5;
                    s += (self.jitter % 16) as f64;
                }
                mv.push(c as u16);
                sc.push(s);
            }
            if mv.is_empty() {
                for &c in &t.onboard {
                    let c = c as usize;
                    if pos.is_legal(c) {
                        mv.push(c as u16);
                        sc.push(move_score(pos, c, me) - t.cheb_center[c] as f64 - so[c] as f64 * 1e-6);
                    }
                }
            }
        }
        let n = mv.len();
        let lim = n.min(beam);
        for i in 0..lim {
            let mut bi = i;
            for j in i + 1..n {
                if sc[j] > sc[bi] {
                    bi = j;
                }
            }
            if bi != i {
                mv.swap(i, bi);
                sc.swap(i, bi);
            }
        }
        mv.truncate(lim);
        sc.truncate(lim);
        self.mbuf[ply] = mv;
        self.sbuf[ply] = sc;
        lim
    }

    fn negamax(&mut self, pos: &mut Position, depth: i32, mut alpha: i32, beta: i32, ply: usize) -> i32 {
        if pos.winner != 0 {
            return -(WIN - ply as i32);
        }
        self.nodes += 1;
        self.check();
        if self.abort {
            return 0;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.n4(me) > 0 {
            return WIN - ply as i32 - 1;
        }
        if pos.captures[me as usize] == 4 && pos.find_capture(me).is_some() {
            return WIN - ply as i32 - 1;
        }
        if pos.is_full() {
            return 0;
        }
        if depth <= 0 || ply >= MAXPLY - 4 {
            return self.qsearch(pos, alpha, beta, ply, 0);
        }
        // mate-distance pruning
        let mate = WIN - ply as i32 - 1;
        if alpha >= mate {
            return alpha;
        }
        let t = tables();
        let s = pos.canon_sym();
        let key = pos.keys[s];
        let mut tt_move = None;
        if let Some((sc, m, d, f)) = self.tt.probe(key) {
            if m != u16::MAX {
                let c = t.sym[t.sym_inv[s]][m as usize] as usize;
                if c < SIZE && pos.board[c] == EMPTY {
                    tt_move = Some(c);
                }
            }
            if d as i32 >= depth {
                let v = if sc > WIN_BOUND {
                    sc - ply as i32
                } else if sc < -WIN_BOUND {
                    sc + ply as i32
                } else {
                    sc
                };
                if f == EXACT || (f == LOWER && v >= beta) || (f == UPPER && v <= alpha) {
                    return v;
                }
            }
        }
        let forced = pos.n4(opp) > 0;
        let beam = if forced { MAXMOVES } else { self.min_beam.max(self.beam.saturating_sub(ply >> 1)) };
        let n = self.gen_moves(pos, ply, beam, tt_move, s);
        if n == 0 {
            return -(WIN - ply as i32 - 2);
        }
        let new_depth = depth - 1 + if forced && n <= 3 { 1 } else { 0 };
        let orig_alpha = alpha;
        let mut best = -INF;
        let mut best_move: Option<usize> = None;
        for i in 0..n {
            let m = self.mbuf[ply][i] as usize;
            let quiet = !forced && self.sbuf[ply][i] < 250.0;
            pos.make(m);
            let mut v;
            if i == 0 {
                v = -self.negamax(pos, new_depth, -beta, -alpha, ply + 1);
            } else {
                let red = if self.lmr && quiet && depth >= 3 && i >= 3 && pos.n4(me) == 0 {
                    if i >= 8 { 2 } else { 1 }
                } else {
                    0
                };
                v = -self.negamax(pos, new_depth - red, -alpha - 1, -alpha, ply + 1);
                if red > 0 && v > alpha && !self.abort {
                    v = -self.negamax(pos, new_depth, -alpha - 1, -alpha, ply + 1);
                }
                if v > alpha && v < beta && !self.abort {
                    v = -self.negamax(pos, new_depth, -beta, -alpha, ply + 1);
                }
            }
            pos.undo();
            if self.abort {
                return 0;
            }
            if v > best {
                best = v;
                best_move = Some(m);
                if v > alpha {
                    alpha = v;
                    if alpha >= beta {
                        self.hist[m] += (depth * depth) as f64;
                        if !forced {
                            let k = &mut self.killers[ply];
                            if k[0] != m as u16 {
                                k[1] = k[0];
                                k[0] = m as u16;
                            }
                        }
                        break;
                    }
                }
            }
        }
        let flag = if best <= orig_alpha {
            UPPER
        } else if best >= beta {
            LOWER
        } else {
            EXACT
        };
        let stored = if best > WIN_BOUND {
            best + ply as i32
        } else if best < -WIN_BOUND {
            best - ply as i32
        } else {
            best
        };
        let mv = best_move.map(|m| t.sym[s][m]).unwrap_or(u16::MAX);
        self.tt.store(key, stored, mv, depth.min(127) as i8, flag);
        best
    }

    fn qsearch(&mut self, pos: &mut Position, mut alpha: i32, beta: i32, ply: usize, qd: i32) -> i32 {
        if pos.winner != 0 {
            return -(WIN - ply as i32);
        }
        self.nodes += 1;
        self.check();
        if self.abort {
            return 0;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.n4(me) > 0 {
            return WIN - ply as i32 - 1;
        }
        if pos.captures[me as usize] == 4 && pos.find_capture(me).is_some() {
            return WIN - ply as i32 - 1;
        }
        let mut mv = std::mem::take(&mut self.mbuf[ply]);
        mv.clear();
        if pos.n4(opp) > 0 {
            if qd >= self.q_max || ply >= MAXPLY - 2 {
                self.mbuf[ply] = mv;
                return evaluate(pos, &self.w) - 300;
            }
            pos.five_cells(opp, &mut mv);
            pos.capture_moves(me, &mut mv);
            let mut best = -(WIN - ply as i32 - 2);
            for i in 0..mv.len() {
                let m = mv[i] as usize;
                pos.make(m);
                let v = -self.qsearch(pos, -beta, -alpha.max(best), ply + 1, qd + 1);
                pos.undo();
                if self.abort {
                    self.mbuf[ply] = mv;
                    return 0;
                }
                if v > best {
                    best = v;
                    if best >= beta {
                        break;
                    }
                }
            }
            self.mbuf[ply] = mv;
            return best;
        }
        let mut stand = evaluate(pos, &self.w);
        if stand >= beta || qd >= self.q_max || pos.n3(me) == 0 || ply >= MAXPLY - 2 {
            self.mbuf[ply] = mv;
            return stand;
        }
        if stand > alpha {
            alpha = stand;
        }
        let t = tables();
        let (cm, co) = (&pos.cnt[me as usize], &pos.cnt[opp as usize]);
        let so = &t.sym[pos.canon_sym()];
        let mut sc: [f64; 64] = [0.0; 64];
        for w in 0..NWIN {
            if cm[w] != 3 || co[w] != 0 {
                continue;
            }
            for &c in &t.win_cells[w] {
                if pos.board[c as usize] != EMPTY || mv.contains(&c) || mv.len() >= 64 {
                    continue;
                }
                sc[mv.len()] = move_score(pos, c as usize, me) - so[c as usize] as f64 * 1e-6;
                mv.push(c);
            }
        }
        let n = mv.len();
        let lim = n.min(6);
        for i in 0..lim {
            let mut bi = i;
            for j in i + 1..n {
                if sc[j] > sc[bi] {
                    bi = j;
                }
            }
            mv.swap(i, bi);
            sc.swap(i, bi);
        }
        for i in 0..lim {
            let m = mv[i] as usize;
            pos.make(m);
            let v = -self.qsearch(pos, -beta, -alpha, ply + 1, qd + 1);
            pos.undo();
            if self.abort {
                self.mbuf[ply] = mv;
                return 0;
            }
            if v > stand {
                stand = v;
                if v > alpha {
                    alpha = v;
                    if v >= beta {
                        break;
                    }
                }
            }
        }
        self.mbuf[ply] = mv;
        stand
    }

    /// Root moves, one per symmetry class, with ordering scores.
    pub fn root_moves(&mut self, pos: &Position, all: bool) -> Vec<(usize, f64)> {
        let t = tables();
        let list: Vec<usize> = if all {
            pos.legal_moves()
        } else {
            let n = self.gen_moves(pos, 0, MAXMOVES, None, pos.canon_sym());
            self.mbuf[0][..n].iter().map(|&c| c as usize).collect()
        };
        let stab = pos.stabilizer();
        let mut out = Vec::with_capacity(list.len());
        let mut seen = std::collections::HashSet::new();
        for m in list {
            let rep = stab.iter().map(|&s| t.sym[s][m]).min().unwrap();
            if seen.insert(rep) {
                out.push(m);
            }
        }
        let so = &t.sym[pos.canon_sym()];
        let me = pos.to_move;
        out.into_iter().map(|m| (m, move_score(pos, m, me) - so[m] as f64 * 1e-6)).collect()
    }

    fn setup(&mut self, o: &Opts) {
        self.nodes = 0;
        self.abort = false;
        self.max_nodes = o.max_nodes;
        self.deadline = if o.time_ms > 0 { Some(crate::clock::now_ms() + o.time_ms as f64) } else { None };
        self.beam = o.beam;
        self.min_beam = o.min_beam;
        self.q_max = o.q_max;
        self.radius = o.radius.clamp(1, 3);
        self.lmr = o.lmr;
        self.hist.iter_mut().for_each(|h| *h = 0.0);
        self.killers = [[u16::MAX; 2]; MAXPLY];
    }

    /// The value of `pos` (side to move) by iterative deepening to `depth` within `nodes`; for tree building.
    /// Returns (value, nodes used).
    pub fn probe(&mut self, pos: &mut Position, depth: i32, nodes: u64, beam: usize) -> (i32, u64) {
        self.nodes = 0;
        self.abort = false;
        self.max_nodes = u64::MAX;
        self.deadline = None;
        self.beam = beam;
        self.min_beam = beam.min(6);
        self.q_max = 8;
        self.radius = 2;
        self.lmr = true;
        let root = pos.move_count;
        let mut v = self.qsearch(pos, -INF, INF, 0, 0);
        self.max_nodes = nodes;
        for d in 1..=depth {
            let x = self.negamax(pos, d, -INF, INF, 0);
            while pos.move_count > root {
                pos.undo();
            }
            if self.abort {
                break;
            }
            v = x;
            if v.abs() > WIN_BOUND {
                break;
            }
        }
        (v, self.nodes)
    }

    /// Iterative deepening from `pos` (restored on return).
    pub fn search(&mut self, pos: &mut Position, o: &Opts) -> Result {
        let t0 = crate::clock::now_ms();
        self.setup(o);
        let me = pos.to_move;
        let multi = o.multi_pv.max(1);
        let mut root = self.root_moves(pos, o.all_moves);
        if root.is_empty() {
            return Result::default();
        }
        root.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        if o.root_beam > 0 && root.len() > o.root_beam {
            root.truncate(o.root_beam);
        }
        if let Some(wm) = pos.winning_move(me) {
            return Result {
                mv: Some(wm),
                score: WIN - 1,
                depth: 1,
                nodes: 1,
                lines: vec![Line { mv: wm, score: WIN - 1, pv: vec![wm] }],
                all: vec![(wm, WIN - 1)],
                ms: 0,
            };
        }
        let mut scores: Vec<(usize, i32, i32)> = root.iter().map(|&(m, _)| (m, -INF, 0)).collect();
        let mut done: Option<Vec<(usize, i32)>> = None;
        let mut done_depth = 0;
        let root_count = pos.move_count;
        'deep: for depth in 1..=o.max_depth {
            let mut kth = -INF;
            for i in 0..scores.len() {
                let m = scores[i].0;
                pos.make(m);
                let mut v;
                if i < multi {
                    v = -self.negamax(pos, depth - 1, -INF, INF, 1);
                } else {
                    v = -self.negamax(pos, depth - 1, -kth - 1, -kth, 1);
                    if v > kth && !self.abort {
                        v = -self.negamax(pos, depth - 1, -INF, -kth, 1);
                    }
                }
                pos.undo();
                if self.abort {
                    break 'deep;
                }
                scores[i].1 = v;
                scores[i].2 = depth;
                if i + 1 >= multi {
                    let mut s: Vec<i32> = scores[..=i].iter().map(|x| x.1).collect();
                    s.sort_unstable_by(|a, b| b.cmp(a));
                    kth = s[multi - 1];
                }
            }
            scores.sort_by(|a, b| b.1.cmp(&a.1));
            done = Some(scores.iter().map(|x| (x.0, x.1)).collect());
            done_depth = depth;
            if scores[0].1.abs() > WIN_BOUND {
                break;
            }
            if scores.len() == 1 && depth >= 2 {
                break;
            }
            if let Some(d) = self.deadline {
                let now = crate::clock::now_ms();
                if now - t0 > (d - t0) * 0.45 {
                    break;
                }
            }
        }
        while pos.move_count > root_count {
            pos.undo();
        }
        if self.abort {
            if let Some(d) = &mut done {
                let prev = d[0].1;
                let mut better: Vec<&(usize, i32, i32)> = scores.iter().filter(|x| x.2 == done_depth + 1 && x.1 > prev).collect();
                better.sort_by(|a, b| b.1.cmp(&a.1));
                if let Some(b) = better.first() {
                    let (bm, bs) = (b.0, b.1);
                    d.retain(|x| x.0 != bm);
                    d.insert(0, (bm, bs));
                }
            }
        }
        let done = done.unwrap_or_else(|| root.iter().map(|&(m, o)| (m, if o > 1e6 { WIN - 2 } else { 0 })).collect());
        let lines: Vec<Line> = done.iter().take(multi).map(|&(m, s)| Line { mv: m, score: s, pv: self.pv_from(pos, m) }).collect();
        Result {
            mv: Some(done[0].0),
            score: done[0].1,
            depth: done_depth,
            nodes: self.nodes,
            lines,
            all: done,
            ms: (crate::clock::now_ms() - t0) as u64,
        }
    }

    pub fn pv_from(&self, pos: &mut Position, first: usize) -> Vec<usize> {
        let t = tables();
        let mut pv = vec![first];
        pos.make(first);
        let mut made = 1;
        for _ in 0..20 {
            if pos.winner != 0 {
                break;
            }
            let s = pos.canon_sym();
            let Some((_, m, _, _)) = self.tt.probe(pos.keys[s]) else { break };
            if m == u16::MAX {
                break;
            }
            let c = t.sym[t.sym_inv[s]][m as usize] as usize;
            if c >= SIZE || !pos.is_legal(c) {
                break;
            }
            pv.push(c);
            pos.make(c);
            made += 1;
        }
        for _ in 0..made {
            pos.undo();
        }
        pv
    }
}

/// Lazy SMP: `threads` searchers share one table; helpers search with perturbed ordering and the main thread's
/// result is returned. With one thread this is `Searcher::search`.
pub fn search_parallel(tt: &Arc<Tt>, pos: &Position, o: &Opts) -> Result {
    let threads = o.threads.max(1);
    let stop = Arc::new(AtomicBool::new(false));
    std::thread::scope(|scope| {
        for h in 1..threads {
            let tt = tt.clone();
            let stop = stop.clone();
            let mut p = pos.clone();
            let mut o2 = o.clone();
            o2.multi_pv = 1;
            o2.max_nodes = u64::MAX;
            scope.spawn(move || {
                let mut s = Searcher::with_tt(tt);
                s.stop = stop;
                s.jitter = 0x9e37_79b9u32.wrapping_mul(h as u32 + 1);
                s.search(&mut p, &o2);
            });
        }
        let mut s = Searcher::with_tt(tt.clone());
        let mut p = pos.clone();
        let r = s.search(&mut p, o);
        stop.store(true, Ordering::Relaxed);
        r
    })
}

pub fn score_text(v: i32) -> String {
    if v > WIN_BOUND {
        format!("Win in {}", (WIN - v + 1) / 2)
    } else if v < -WIN_BOUND {
        format!("Loss in {}", (WIN + v + 1) / 2)
    } else {
        format!("{}{:.2}", if v > 0 { "+" } else { "" }, v as f64 / 100.0)
    }
}
