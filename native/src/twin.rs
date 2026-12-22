//! Mirror and shift twins (docs/state-reduction.md, strategy 1; `--twin-replay`, off by default).
//!
//! Two positions are twins when a lattice isometry of the plane (a reflection, a rotation about any point, half
//! point or square centre, a translation, or a product of these) maps the stones, colours, captures and side to
//! move of one onto the other. The table merges only the 8 symmetries about K10 (`Position::canon_key`), so a twin
//! under any other isometry is a separate entry: H8 needed its own proof although its mirror K8 was proven.
//!
//! Every lattice isometry is one of the 8 symmetries about K10 after a translation (g(x) = A x + b equals the K10
//! symmetry with matrix A after the translation by A^-1 (b - c) + c, c = K10). So the twins of a position are
//! found by translating it over the board and reading each translate's canonical key in the table: at most 361
//! lookups, no new key and no table change. A proven twin is never taken as a proof here. It is a template for
//! `Dfpn::replay_mapped`, which plays the template's attacker moves through the cell map and checks everything
//! else in the real position, step by step, as every replay does: the defender's replies are generated in the
//! real position by the usual rules, leaves are re-solved there, and a reply with no counterpart on the
//! template's board (near an edge) must be covered by the template's own pass proof or the replay fails.
//!
//! The map's orientation matters for the hit rate, not for soundness: the continuous-four searches break ties by
//! cell, so the template's zones are those of the orientation its proof was searched in. Of the 8 orientations of
//! a translate, the ones sharing the most stones with the real position come first (twins in one tree are
//! reached from common ancestors, in the tree's orientation). `ProveOpts::twin_hint` adds the four-line hint: at a
//! quiet defender node whose real list has replies the template does not cover, the template's continuous-four
//! line (searched again in the template, mapped) is tried first by a second search in the real position, and its
//! list is used when it leaves fewer replies uncovered. That changes only the order of the attacker's tries in a
//! complete search; the list is still the zone of a win found in the real position (the rule every job uses).

use crate::board::*;
use crate::dfpn::{Dfpn, Table, attacker_salt};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// No cell (off the board on the other side of a map).
pub const NOCELL: u16 = u16::MAX;

/// A lattice isometry g between a real position and its template: `fwd[c]` = g(c) for a real cell c, `inv[t]` =
/// g^-1(t) for a template cell t, `NOCELL` where the image is off the board (or c is no cell). g(c) =
/// `sym[s][c + (dx, dy)]`.
#[derive(Clone)]
pub struct CellMap {
    pub fwd: Box<[u16; SIZE]>,
    pub inv: Box<[u16; SIZE]>,
    pub s: usize,
    pub dx: i32,
    pub dy: i32,
}

/// The board cell `c` moved by (dx, dy), if that is on the board.
#[inline]
pub fn shift(c: usize, dx: i32, dy: i32) -> Option<usize> {
    let (x, y) = (col_of(c) + dx, row_of(c) + dy);
    (x >= 0 && y >= 0 && x < N as i32 && y < N as i32).then(|| idx(x as usize, y as usize))
}

impl CellMap {
    pub fn new(s: usize, dx: i32, dy: i32) -> CellMap {
        let t = tables();
        let mut fwd = Box::new([NOCELL; SIZE]);
        let mut inv = Box::new([NOCELL; SIZE]);
        for &c in &t.onboard {
            if let Some(m) = shift(c as usize, dx, dy) {
                let g = t.sym[s][m];
                fwd[c as usize] = g;
                inv[g as usize] = c;
            }
        }
        CellMap { fwd, inv, s, dx, dy }
    }
    /// The isometry as text: the K10 symmetry and the shift (columns right, rows down).
    pub fn describe(&self) -> String {
        format!("sym {} after shift ({:+}, {:+})", self.s, self.dx, self.dy)
    }
}

/// `pos` played through `f`: every move of its history mapped, made without legality checks (the first stone
/// need not be K10), so captures and wins happen as in `pos` (an isometry keeps the capture and five patterns, and
/// every cell of the history is on the board on both sides). None when a cell of the history has no image.
pub fn mapped_position(pos: &Position, f: impl Fn(usize) -> u16) -> Option<Position> {
    let mut q = Position::new(pos.tournament);
    for i in 0..pos.move_count {
        let m = f(pos.hist[i] as usize);
        if m == NOCELL || q.board[m as usize] != EMPTY {
            return None;
        }
        q.make(m as usize);
    }
    if q.to_move != pos.to_move || q.captures != pos.captures || q.winner != pos.winner {
        // a pass (`flip_side`) in the position: the side to move is not the history's
        if q.captures == pos.captures && q.winner == pos.winner && q.to_move != pos.to_move {
            crate::threat::flip_side(&mut q);
            return Some(q);
        }
        return None;
    }
    Some(q)
}

/// A proven twin: the template position (on the board, in the orientation `map` gives), the map from the real
/// position to it, and how many of the real position's stones it has on the same cells.
pub struct Twin {
    pub tpl: Position,
    pub map: CellMap,
    pub overlap: usize,
}

/// Counters of every twin replay in the process (`summary`).
pub struct Counters {
    /// positions searched for twins, those with at least one proven twin
    pub searches: AtomicU64,
    pub found: AtomicU64,
    /// mapped replays, proven, their steps, and the failures skipped by the memo
    pub tries: AtomicU64,
    pub hits: AtomicU64,
    pub steps: AtomicU64,
    pub memo: AtomicU64,
    /// four-line hint: quiet nodes where the real list left replies uncovered, hinted searches that found a
    /// win, lists taken because they left fewer uncovered, and leaves won by a hinted search
    pub hint_nodes: AtomicU64,
    pub hint_found: AtomicU64,
    pub hint_better: AtomicU64,
    pub hint_leaves: AtomicU64,
    /// tree hooks: OR leaves, AND leaves and reply-stage replies proven by a twin; OR candidates put first
    pub or_leaf: AtomicU64,
    pub and_leaf: AtomicU64,
    pub replies: AtomicU64,
    pub cands_first: AtomicU64,
    /// repairs (`ProveOpts::twin_repair`): searches, proofs, their MID calls; replies tried and proven by the
    /// real node's own pass proof
    pub repairs: AtomicU64,
    pub repair_hits: AtomicU64,
    pub repair_calls: AtomicU64,
    pub own_pass: AtomicU64,
    pub own_pass_hits: AtomicU64,
    /// nodes proven by the proof tree's twin sweep
    pub swept: AtomicU64,
}

pub static COUNTERS: Counters = Counters {
    searches: AtomicU64::new(0),
    found: AtomicU64::new(0),
    tries: AtomicU64::new(0),
    hits: AtomicU64::new(0),
    steps: AtomicU64::new(0),
    memo: AtomicU64::new(0),
    hint_nodes: AtomicU64::new(0),
    hint_found: AtomicU64::new(0),
    hint_better: AtomicU64::new(0),
    hint_leaves: AtomicU64::new(0),
    or_leaf: AtomicU64::new(0),
    and_leaf: AtomicU64::new(0),
    replies: AtomicU64::new(0),
    cands_first: AtomicU64::new(0),
    repairs: AtomicU64::new(0),
    repair_hits: AtomicU64::new(0),
    repair_calls: AtomicU64::new(0),
    own_pass: AtomicU64::new(0),
    own_pass_hits: AtomicU64::new(0),
    swept: AtomicU64::new(0),
};

/// The process's twin counters as one line.
pub fn summary() -> String {
    let c = &COUNTERS;
    let g = |a: &AtomicU64| a.load(Relaxed);
    format!(
        "twin replay: {} positions searched, {} with a proven twin; mapped replays {}/{} proven ({} steps, {} skipped by the memo); four-line hint: {} quiet nodes uncovered, {} hinted wins, {} lists taken, {} leaves; repairs {}/{} ({} MID calls), own pass proof {}/{}; tree: {} OR leaves, {} AND leaves, {} replies proven by a twin, {} by the sweep, {} OR candidates put first",
        g(&c.searches),
        g(&c.found),
        g(&c.hits),
        g(&c.tries),
        g(&c.steps),
        g(&c.memo),
        g(&c.hint_nodes),
        g(&c.hint_found),
        g(&c.hint_better),
        g(&c.hint_leaves),
        g(&c.repair_hits),
        g(&c.repairs),
        g(&c.repair_calls),
        g(&c.own_pass_hits),
        g(&c.own_pass),
        g(&c.or_leaf),
        g(&c.and_leaf),
        g(&c.replies),
        g(&c.swept),
        g(&c.cands_first)
    )
}

/// Whether `--twin-log` is on the command line (one stderr line per mapped replay).
pub fn log_on() -> bool {
    static LOG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *LOG.get_or_init(|| std::env::args().any(|a| a == "--twin-log"))
}

/// The proven twins of `pos` in `tt` for attacker `att` (entries `d` takes as templates, `Dfpn::template_ok`),
/// other than `pos`'s own entry: one per translation whose translate is proven, each in the orientations that
/// share the most stones with `pos` (`orients` of them at most, distinct positions only), best first; at most
/// `max` in all.
pub fn find_twins(d: &Dfpn, tt: &Table, pos: &Position, att: u8, max: usize, orients: usize) -> Vec<Twin> {
    COUNTERS.searches.fetch_add(1, Relaxed);
    let t = tables();
    if pos.move_count == 0 || max == 0 {
        return Vec::new();
    }
    // every cell of the history must stay on the board (captured stones included)
    let (mut x0, mut x1, mut y0, mut y1) = (i32::MAX, i32::MIN, i32::MAX, i32::MIN);
    for i in 0..pos.move_count {
        let c = pos.hist[i] as usize;
        x0 = x0.min(col_of(c));
        x1 = x1.max(col_of(c));
        y0 = y0.min(row_of(c));
        y1 = y1.max(row_of(c));
    }
    let stones: Vec<(usize, usize)> = (0..pos.n_stones).map(|i| pos.stones[i] as usize).map(|c| (c, pos.board[c] as usize * SIZE)).collect();
    // the keys' part that is not stones (captures, side to move): the same in every translate
    let mut rest = pos.keys[0];
    for &(c, b) in &stones {
        rest ^= t.z[b + c];
    }
    let own = pos.canon_key();
    let salt = attacker_salt(att);
    let mut found: Vec<(i32, i32)> = Vec::new();
    for dy in -y0..(N as i32 - y1) {
        for dx in -x0..(N as i32 - x1) {
            if dx == 0 && dy == 0 {
                continue;
            }
            let mut ks = [rest; 8];
            for &(c, b) in &stones {
                let m = (c as isize + dx as isize + dy as isize * W as isize) as usize;
                for (s, k) in ks.iter_mut().enumerate() {
                    *k ^= t.z[b + t.sym[s][m] as usize];
                }
            }
            let canon = ks.iter().copied().min().unwrap();
            if canon == own {
                continue;
            }
            if tt.get(canon ^ salt).is_some_and(|e| d.template_ok(&e)) {
                found.push((dx, dy));
            }
        }
    }
    if !found.is_empty() {
        COUNTERS.found.fetch_add(1, Relaxed);
    }
    // nearest translations first
    found.sort_by_key(|&(dx, dy)| dx.abs().max(dy.abs()));
    let mut out: Vec<Twin> = Vec::new();
    for (dx, dy) in found {
        let mut cands: Vec<Twin> = Vec::new();
        for s in 0..8 {
            let map = CellMap::new(s, dx, dy);
            let Some(tpl) = mapped_position(pos, |c| map.fwd[c]) else { continue };
            if cands.iter().any(|x| x.tpl.keys[0] == tpl.keys[0]) {
                continue;
            }
            let overlap = (0..pos.n_stones).map(|i| pos.stones[i] as usize).filter(|&c| tpl.board[c] == pos.board[c]).count();
            cands.push(Twin { tpl, map, overlap });
        }
        // stable: ties keep the symmetry order
        cands.sort_by_key(|x| std::cmp::Reverse(x.overlap));
        out.extend(cands.into_iter().take(orients.max(1)));
        if out.len() >= max {
            break;
        }
    }
    out.truncate(max);
    out
}

/// Tries to prove `pos` by replaying its proven twins (`find_twins`, `d.o.twin_max` of them in
/// `d.o.twin_orients` orientations each), `budget` steps each. Returns the twin that proved it (its description).
pub fn prove_by_twin(d: &mut Dfpn, tt: &Table, pos: &mut Position, att: u8, budget: i64) -> Option<String> {
    let twins = find_twins(d, tt, pos, att, d.o.twin_max, d.o.twin_orients);
    for tw in twins {
        let t0 = std::time::Instant::now();
        let s0 = d.stats.sim_nodes;
        let r = d.replay_mapped(pos, &tw.tpl, &tw.map, budget);
        let steps = d.stats.sim_nodes - s0;
        if log_on() {
            let line = |p: &Position| p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
            eprintln!(
                "twin replay [{}] from [{}] ({}, {} stones shared): {}, {steps} steps, {:.1} s",
                line(pos),
                line(&tw.tpl),
                tw.map.describe(),
                tw.overlap,
                r,
                t0.elapsed().as_secs_f64()
            );
        }
        if r {
            return Some(format!("{} ({} steps)", tw.map.describe(), steps));
        }
    }
    None
}

/// The proven twin's best move at attacker node `pos`, mapped into `pos` (legal there), from the first twin with a
/// usable best move: a candidate to put first (order only).
pub fn twin_move(d: &Dfpn, tt: &Table, pos: &Position, att: u8) -> Option<u16> {
    if pos.to_move != att {
        return None;
    }
    for tw in find_twins(d, tt, pos, att, d.o.twin_max, 1) {
        let Some(e) = d.entry(&tw.tpl) else { continue };
        if e.pn != 0 || e.best == crate::dfpn::NOMOVE {
            continue;
        }
        let t = tables();
        let b = t.sym[t.sym_inv[tw.tpl.canon_sym()]][e.best as usize] as usize;
        let m = tw.map.inv[b];
        if m != NOCELL && pos.board[m as usize] == EMPTY && pos.is_legal(m as usize) {
            return Some(m);
        }
    }
    None
}
