//! Lab only (cargo feature `labels`; G1 in docs/gpu-ideas-2026-12-01.md, PLAN row D6): a label recorder and an
//! oracle for df-pn's attacker move order.
//!
//! `--dump-labels FILE`: at every attacker (OR) node of `Dfpn::mid` that ends proven, one line with the position,
//! each candidate's MID calls summed over every visit of the node, each child's status when the node was proven,
//! the hidden-threat and win-history flags of the move list as first generated, and the proven child. Everything
//! lives in a side map keyed by the table key (canonical, salted with the attacker); the hooks only read the
//! search's state and never touch the table, the VCF fail tables, the replay memo or the win history, so a run
//! with the recorder makes exactly the same MID calls as one without.
//!
//! `--oracle-first FILE`: reads such a file (key -> proven child) and, at every attacker node whose key it holds,
//! moves that child to the front of the move list with the smallest initial proof number, so df-pn tries it
//! first (inserting it if the list lacks it). `--oracle-force` also starts the node's widening window at that one
//! child: the others are tried only once it is disproven. Both are attacker restrictions or reorderings, so the
//! proofs stay sound; they measure the ceiling of any learned move order. Variants: `--oracle-weight K` adds K to
//! the other children's initial proof numbers (a confident soft prior); `--oracle-drop P` withholds the oracle at
//! P% of the keys and `--oracle-wrong P` names a wrong child (the list's first other move) at P% of them (by a
//! hash of the key), to see how the gain falls with the accuracy of a real predictor. `--oracle-last` is the
//! downside bracket: the proven child goes last with the largest initial proof number (never forced, never
//! inserted). `--oracle-tree` applies the same choice to the tree's own attacker lists (`order::order_cands`), which
//! the hook in `Dfpn::mid` does not see: without it the oracle orders the jobs only.
//!
//! `dfpn-tree` also adds the attacker nodes its top tree proved from their children (kind T, best move only), so
//! that the oracle knows the winning move at the root of a job whose position run 1 proved above the jobs.
//!
//! Dump format: '#' lines are comments; each record is tab-separated:
//! key att to_move cap1 cap2 kind best visits calls proofs black white cands
//! - key: table key (hex); att: attacker; kind: F forced (answers to a four or capture win), R root list,
//!   E engine-ranked, N normal, M normal restricted by a must-defend zone, ? flags unknown
//! - best, black, white and the candidates' cells are in the canonical orientation (`Position::canon_sym`)
//! - visits / calls: mid() visits of the node and their MID calls (subtree included), summed over all visits;
//!   proofs: times the node ended proven (more than 1 after a table eviction)
//! - cands: space-separated cell:w:flags:rank:hist:calls:st in move-list order (w: initial proof number weight;
//!   flags: 1 hidden check run, 2 hidden threat found, 4 win-history extra, 8 kept past the width, 16 not in the
//!   first list, 32 flags unknown; rank: static move_score rank, 255 none; hist: win-history count; calls: MID
//!   calls under this child summed over all visits; st: P proven, D disproven, O open, U never searched)

use super::{Child, Dfpn, NOMOVE, actual_move, attacker_salt, canon_move};
use crate::board::*;
use std::cell::RefCell;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

pub const F_CHECKED: u8 = 1;
pub const F_HIDDEN: u8 = 2;
pub const F_HIST: u8 = 4;
pub const F_KEPT: u8 = 8;
pub const F_UNLISTED: u8 = 16;
pub const F_NOFLAGS: u8 = 32;

struct Cand {
    cell: u16,
    w: u32,
    flags: u8,
    rank: u8,
    hist: u32,
    calls: u64,
    st: u8,
}

struct Node {
    kind: u8,
    cands: Vec<Cand>,
    visits: u32,
    calls: u64,
    best: u16,
    proofs: u32,
    to_move: u8,
    caps: [u8; 2],
    stones: (String, String),
}

impl Default for Node {
    fn default() -> Node {
        Node { kind: 0, cands: Vec::new(), visits: 0, calls: 0, best: NOMOVE, proofs: 0, to_move: 0, caps: [0; 2], stones: (String::new(), String::new()) }
    }
}

pub struct Lab {
    dump: Option<String>,
    nodes: Mutex<HashMap<u64, Node>>,
    oracle: HashMap<u64, u16>,
    force: bool,
    weight: u32,
    drop: u64,
    wrong: u64,
    /// `--oracle-last`: the proven child last instead of first (never inserted, never forced)
    last: bool,
    /// `--oracle-tree`: also order the tree's attacker lists (`order::order_cands`)
    tree: bool,
    /// oracle: attacker lists seen, keys held, child already first, moved inside the first widening window,
    /// moved from beyond it, inserted (not in the list), not playable, withheld (drop), wrong child named
    ost: [AtomicU64; 9],
    /// the same for the tree's lists (`tree_order`; "inside the first window" is unused there)
    tst: [AtomicU64; 9],
    /// D16 (forced oracle): frames that started with the oracle's child alone, frames whose window widened past it
    /// (the forced child disproven: fallback), frames that ended proven by the forced child, proven by another
    /// child, disproven
    fst: [AtomicU64; 7],
    /// D16: keys whose forced child failed at least once
    fkeys: Mutex<std::collections::HashSet<u64>>,
    /// D16 `--oracle-budget K` (0: off): a node is forced only while the MID calls spent under its forced child
    /// (all frames) stay under max(`--oracle-budget-min`, K x the label run's calls under that child); past it the
    /// node runs as without the oracle (a frame already forcing widens to the normal window)
    budget_k: u64,
    budget_min: u64,
    /// label run's MID calls under the proven child, by key (`--oracle-budget`)
    lcalls: HashMap<u64, u64>,
    /// MID calls spent under the forced child, by key (`--oracle-budget`)
    spent: Mutex<HashMap<u64, u64>>,
    /// D16 `--oracle-keep-dn`: a forced node reports the disproof number of its normal window (the sum over its
    /// first `widen_step` children) instead of the forced child's alone, so that its parent sees the same
    /// disproof number as without the oracle; only the forced child is searched
    keep_dn: bool,
}

static LAB: OnceLock<Lab> = OnceLock::new();

thread_local! {
    /// the move list being generated: position (keys[0]), node kind, and per candidate (cell, rank, flags, hist)
    static SCRATCH: RefCell<(u64, u8, Vec<(u16, u8, u8, u32)>)> = const { RefCell::new((0, 0, Vec::new())) };
}

fn arg_str(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

/// Reads `--dump-labels FILE`, `--oracle-first FILE` and `--oracle-force`; without the first two every hook is a
/// no-op.
pub fn init(args: &[String]) {
    let dump = arg_str(args, "--dump-labels");
    let ofile = arg_str(args, "--oracle-first");
    if dump.is_none() && ofile.is_none() {
        return;
    }
    let mut oracle = HashMap::new();
    let mut lcalls = HashMap::new();
    if let Some(f) = &ofile {
        let text = std::fs::read_to_string(f).unwrap_or_else(|e| {
            eprintln!("--oracle-first {f}: {e}");
            std::process::exit(2);
        });
        for l in text.lines() {
            if l.starts_with('#') || l.trim().is_empty() {
                continue;
            }
            let v: Vec<&str> = l.split('\t').collect();
            if v.len() < 7 {
                continue;
            }
            if let (Ok(k), Some(c)) = (u64::from_str_radix(v[0], 16), parse_cell(v[6])) {
                oracle.insert(k, c as u16);
                // the label run's calls under the proven child (cands: cell:w:flags:rank:hist:calls:st)
                let calls = v.get(12).and_then(|cs| {
                    cs.split(' ').find_map(|c| {
                        let f: Vec<&str> = c.split(':').collect();
                        (f.len() >= 7 && f[0] == v[6]).then(|| f[5].parse::<u64>().ok()).flatten()
                    })
                });
                lcalls.insert(k, calls.unwrap_or(0));
            }
        }
        eprintln!("labels: oracle of {} proven attacker nodes from {f}{}", oracle.len(), if args.iter().any(|a| a == "--oracle-force") { " (force)" } else { "" });
    }
    let last = args.iter().any(|a| a == "--oracle-last");
    let force = !last && args.iter().any(|a| a == "--oracle-force");
    let tree = args.iter().any(|a| a == "--oracle-tree");
    let num = |k: &str| arg_str(args, k).and_then(|v| v.parse::<u64>().ok()).unwrap_or(0);
    let (weight, drop, wrong) = (num("--oracle-weight") as u32, num("--oracle-drop").min(100), num("--oracle-wrong").min(100));
    let budget_k = num("--oracle-budget");
    let keep_dn = args.iter().any(|a| a == "--oracle-keep-dn");
    if ofile.is_some() && keep_dn {
        eprintln!("labels: forced nodes report their normal window's disproof number (--oracle-keep-dn)");
    }
    let budget_min = arg_str(args, "--oracle-budget-min").and_then(|v| v.parse::<u64>().ok()).unwrap_or(1000);
    if ofile.is_some() && budget_k > 0 {
        eprintln!("labels: forced only within a budget of max({budget_min}, {budget_k} x the label run's calls under the child) per node");
    }
    if ofile.is_some() && (weight > 0 || drop > 0 || wrong > 0 || last || tree) {
        eprintln!("labels: oracle weight {weight}, withheld at {drop}%, wrong at {wrong}% of the keys{}{}", if last { ", proven child LAST" } else { "" }, if tree { ", tree lists too" } else { "" });
    }
    let _ = LAB.set(Lab { dump, nodes: Mutex::new(HashMap::new()), oracle, force, weight, drop, wrong, last, tree, ost: Default::default(), tst: Default::default(), fst: Default::default(), fkeys: Mutex::new(Default::default()), budget_k, budget_min, lcalls, spent: Mutex::new(HashMap::new()), keep_dn });
}

/// D16: a frame of `Dfpn::mid` started with the oracle's child alone in the widening window
pub(super) fn forced_frame() {
    if let Some(l) = LAB.get() {
        l.fst[0].fetch_add(1, Relaxed);
    }
}

/// D16 `--oracle-keep-dn`
pub(super) fn keep_dn() -> bool {
    LAB.get().is_some_and(|l| l.keep_dn)
}

/// D16 `--oracle-budget`: is node `key` past its forcing budget?
fn over_budget(l: &Lab, key: u64) -> bool {
    if l.budget_k == 0 {
        return false;
    }
    let b = l.budget_min.max(l.budget_k.saturating_mul(l.lcalls.get(&key).copied().unwrap_or(0)));
    l.spent.lock().unwrap().get(&key).is_some_and(|&s| s >= b)
}

/// D16 `--oracle-budget`: `calls` MID calls spent under the forced child of node `key`; true when that ends its
/// budget (the frame then widens to the normal window)
pub(super) fn spend(key: u64, calls: u64) -> bool {
    let Some(l) = LAB.get() else { return false };
    if l.budget_k == 0 {
        return false;
    }
    *l.spent.lock().unwrap().entry(key).or_insert(0) += calls;
    if over_budget(l, key) {
        l.fst[5].fetch_add(1, Relaxed);
        return true;
    }
    false
}

/// D16: the forced child of the node `key` was disproven and the window widens (fallback)
pub(super) fn fallback(key: u64) {
    if let Some(l) = LAB.get() {
        l.fst[1].fetch_add(1, Relaxed);
        l.fkeys.lock().unwrap().insert(key);
    }
}

/// D16: a forced frame returns: proven by the forced child (`by_forced`), proven by another, or disproven
pub(super) fn forced_end(pn: u32, dn: u32, by_forced: bool) {
    if let Some(l) = LAB.get() {
        if pn == 0 {
            l.fst[if by_forced { 2 } else { 3 }].fetch_add(1, Relaxed);
        } else if dn == 0 {
            l.fst[4].fetch_add(1, Relaxed);
        }
    }
}

pub(super) fn dumping() -> bool {
    LAB.get().is_some_and(|l| l.dump.is_some())
}

/// gen_moves_inner: a new list starts (position `key0` = keys[0])
pub(super) fn scratch_begin(key0: u64) {
    if dumping() {
        SCRATCH.with(|s| {
            let mut s = s.borrow_mut();
            s.0 = key0;
            s.1 = 0;
            s.2.clear();
        });
    }
}

pub(super) fn scratch_kind(kind: u8) {
    if dumping() {
        SCRATCH.with(|s| s.borrow_mut().1 = kind);
    }
}

/// gen_moves_inner: candidate `c` with its static rank (255: none), flags and win-history count
pub(super) fn note(c: usize, rank: usize, flags: u8, hist: u32) {
    if dumping() {
        SCRATCH.with(|s| {
            let mut s = s.borrow_mut();
            if let Some(e) = s.2.iter_mut().find(|e| e.0 as usize == c) {
                e.2 |= flags;
                e.3 = e.3.max(hist);
            } else {
                s.2.push((c as u16, rank.min(255) as u8, flags, hist));
            }
        });
    }
}

fn status(c: &Child) -> u8 {
    if c.pn == 0 {
        b'P'
    } else if c.dn == 0 {
        b'D'
    } else {
        b'O'
    }
}

impl<'a> Dfpn<'a> {
    pub(super) fn lab_key(&self, pos: &Position) -> u64 {
        pos.canon_key() ^ attacker_salt(self.attacker)
    }

    /// mid(), attacker node: records the move list as first generated, then applies the oracle. Returns the list
    /// and whether the widening window starts at the oracle's child alone.
    pub(super) fn lab_moves(&self, pos: &Position, mut moves: Vec<(u16, u32)>) -> (Vec<(u16, u32)>, bool) {
        let Some(l) = LAB.get() else { return (moves, false) };
        let key = self.lab_key(pos);
        if l.dump.is_some() {
            let mut map = l.nodes.lock().unwrap();
            let n = map.entry(key).or_default();
            if n.kind == 0 {
                SCRATCH.with(|s| {
                    let s = s.borrow();
                    let fresh = s.0 == pos.keys[0] && s.1 != 0;
                    n.kind = if fresh { s.1 } else { b'?' };
                    for (i, &(m, w)) in moves.iter().enumerate() {
                        let (rank, mut flags, hist) = match s.2.iter().find(|e| e.0 == m) {
                            Some(e) if fresh => (e.1, e.2, e.3),
                            _ => (255, if fresh { 0 } else { F_NOFLAGS }, 0),
                        };
                        if fresh && i >= self.o.attacker_width && matches!(n.kind, b'N' | b'M' | b'E') {
                            flags |= F_KEPT;
                        }
                        n.cands.push(Cand { cell: canon_move(pos, m), w, flags, rank, hist, calls: 0, st: b'O' });
                    }
                });
            }
        }
        if l.oracle.is_empty() {
            return (moves, false);
        }
        if l.force && over_budget(l, key) {
            // D16 `--oracle-budget`: past its budget the node runs without the oracle
            l.fst[6].fetch_add(1, Relaxed);
            return (moves, false);
        }
        let cells: Vec<u16> = moves.iter().map(|e| e.0).collect();
        let Some(pick) = choose(l, &l.ost, key, pos, &cells, self.o.widen_step) else { return (moves, false) };
        if l.weight > 0 {
            let keep = match pick {
                Pick::At(i) => Some(i),
                Pick::Insert(_) => None,
            };
            for (j, e) in moves.iter_mut().enumerate() {
                if Some(j) != keep {
                    e.1 = e.1.saturating_add(l.weight);
                }
            }
        }
        match pick {
            Pick::At(i) if l.last => {
                // the downside bracket: the proven child last, with the largest initial proof number
                let wmax = moves.iter().map(|e| e.1).max().unwrap_or(1);
                let mut e = moves.remove(i);
                e.1 = wmax.saturating_add(1);
                moves.push(e);
                return (moves, false);
            }
            Pick::At(i) => {
                let mut e = moves.remove(i);
                e.1 = 1;
                moves.insert(0, e);
            }
            Pick::Insert(am) => moves.insert(0, (am, 1)),
        }
        (moves, l.force)
    }

    /// mid(), attacker node, on return: adds this visit's MID calls per child; when the node ends proven, the
    /// children's statuses and the proven child.
    pub(super) fn lab_visit(&self, pos: &Position, ch: &[Child], calls: &[u64], proven: bool, node_calls: u64) {
        let Some(l) = LAB.get() else { return };
        let key = self.lab_key(pos);
        let mut map = l.nodes.lock().unwrap();
        let n = map.entry(key).or_default();
        n.visits += 1;
        n.calls += node_calls;
        for (k, c) in ch.iter().enumerate() {
            let cm = canon_move(pos, c.mv);
            let i = match n.cands.iter().position(|x| x.cell == cm) {
                Some(i) => i,
                None => {
                    n.cands.push(Cand { cell: cm, w: 0, flags: F_UNLISTED, rank: 255, hist: 0, calls: 0, st: b'O' });
                    n.cands.len() - 1
                }
            };
            n.cands[i].calls += calls[k];
            if proven {
                n.cands[i].st = status(c);
            }
        }
        if proven {
            n.proofs += 1;
            n.best = ch.iter().find(|c| c.pn == 0).map_or(NOMOVE, |c| canon_move(pos, c.mv));
            set_position(n, pos);
        }
    }
}

enum Pick {
    /// the list's move at this index
    At(usize),
    /// a legal move the list lacks
    Insert(u16),
}

/// The oracle's child at attacker node `pos` (oracle key `key`) among `cells`, after the noise variants; None: no
/// label, withheld, or not playable (the list stays as it is). Counts into `st` (see `Lab::ost`).
fn choose(l: &Lab, st: &[AtomicU64; 9], key: u64, pos: &Position, cells: &[u16], window: usize) -> Option<Pick> {
    st[0].fetch_add(1, Relaxed);
    let &cm = l.oracle.get(&key)?;
    st[1].fetch_add(1, Relaxed);
    let am = actual_move(pos, cm);
    let t = tables();
    let stab = pos.stabilizer();
    let mut found = cells.iter().position(|&m| stab.iter().any(|&s| t.sym[s][m as usize] == am));
    // noise: by a hash of the key, withhold the oracle (normal order) or name the list's first other move
    let h = super::mix64(key ^ 0x9e37_79b9_7f4a_7c15) % 100;
    if h < l.drop {
        st[7].fetch_add(1, Relaxed);
        return None;
    }
    if h < l.drop + l.wrong {
        if let Some(j) = (0..cells.len()).find(|&j| Some(j) != found) {
            st[8].fetch_add(1, Relaxed);
            found = Some(j);
        }
    }
    match found {
        Some(i) => {
            let k = if i == 0 { 2 } else if i < window.max(1) { 3 } else { 4 };
            st[k].fetch_add(1, Relaxed);
            Some(Pick::At(i))
        }
        None if !l.last && (am as usize) < SIZE && pos.board[am as usize] == EMPTY && pos.is_legal(am as usize) => {
            st[5].fetch_add(1, Relaxed);
            Some(Pick::Insert(am))
        }
        None => {
            st[6].fetch_add(1, Relaxed);
            None
        }
    }
}

/// `order::order_cands` (`--oracle-tree`): the tree's attacker list at `pos`, the oracle's child first (or last with
/// `--oracle-last`), so that the tree, too, expands and runs jobs on the winning child first.
pub fn tree_order(pos: &Position, att: u8, order: &mut Vec<u16>) {
    let Some(l) = LAB.get() else { return };
    if !l.tree || l.oracle.is_empty() || pos.to_move != att {
        return;
    }
    let key = pos.canon_key() ^ attacker_salt(att);
    match choose(l, &l.tst, key, pos, order, 1) {
        Some(Pick::At(i)) => {
            let m = order.remove(i);
            if l.last { order.push(m) } else { order.insert(0, m) }
        }
        Some(Pick::Insert(am)) => order.insert(0, am),
        None => {}
    }
}

/// The record's position (canonical orientation), once.
fn set_position(n: &mut Node, pos: &Position) {
    if !n.stones.0.is_empty() || !n.stones.1.is_empty() {
        return;
    }
    let t = tables();
    let s = pos.canon_sym();
    let (mut b, mut w): (Vec<usize>, Vec<usize>) = (Vec::new(), Vec::new());
    for &c in &pos.stones[..pos.n_stones] {
        let cc = t.sym[s][c as usize] as usize;
        if pos.board[c as usize] == 1 { b.push(cc) } else { w.push(cc) }
    }
    b.sort_unstable();
    w.sort_unstable();
    let names = |v: &[usize]| v.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(",");
    n.stones = (names(&b), names(&w));
    n.to_move = pos.to_move;
    n.caps = [pos.captures[1], pos.captures[2]];
}

/// `dfpn-tree`, after the run: an attacker node its top tree proved, with the proven child `mv` (kind T). A node
/// a job proved keeps that record.
pub fn tree_proof(pos: &Position, att: u8, mv: u16) {
    let Some(l) = LAB.get() else { return };
    if l.dump.is_none() || pos.to_move != att || mv == NOMOVE {
        return;
    }
    let key = pos.canon_key() ^ attacker_salt(att);
    let mut map = l.nodes.lock().unwrap();
    let n = map.entry(key).or_default();
    if n.best != NOMOVE {
        return;
    }
    n.kind = b'T';
    n.best = canon_move(pos, mv);
    n.proofs = 1;
    n.cands.push(Cand { cell: n.best, w: 0, flags: F_NOFLAGS, rank: 255, hist: 0, calls: 0, st: b'P' });
    set_position(n, pos);
}

/// Writes the dump (proven attacker nodes, sorted by key) and prints the recorder's and the oracle's counts.
pub fn finish() {
    let Some(l) = LAB.get() else { return };
    if !l.oracle.is_empty() {
        let o: Vec<u64> = l.ost.iter().map(|x| x.load(Relaxed)).collect();
        eprintln!(
            "labels: oracle at {} attacker lists: {} keys held; child already first {}, moved up inside the first window {}, moved up from beyond it {}, inserted {}, not playable {}; withheld {}, wrong child {}",
            o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7], o[8]
        );
        if l.force {
            let f: Vec<u64> = l.fst.iter().map(|x| x.load(Relaxed)).collect();
            eprintln!(
                "labels: forced frames {}; fallback (forced child disproven, window widened) {} at {} distinct keys; forced frames ended proven by the forced child {}, proven by another {}, disproven {}; budget ran out in a frame {}, lists left unforced past the budget {}",
                f[0],
                f[1],
                l.fkeys.lock().unwrap().len(),
                f[2],
                f[3],
                f[4],
                f[5],
                f[6]
            );
        }
        if l.tree {
            let o: Vec<u64> = l.tst.iter().map(|x| x.load(Relaxed)).collect();
            eprintln!(
                "labels: oracle at {} tree attacker lists: {} keys held; child already first {}, moved up {}, inserted {}, not playable {}; withheld {}, wrong child {}",
                o[0], o[1], o[2], o[4], o[5], o[6], o[7], o[8]
            );
        }
    }
    let Some(path) = &l.dump else { return };
    let map = l.nodes.lock().unwrap();
    let mut keys: Vec<u64> = map.iter().filter(|(_, n)| n.best != NOMOVE).map(|(&k, _)| k).collect();
    keys.sort_unstable();
    let mut out = String::new();
    out.push_str("# g1-labels v1 (native/src/dfpn/labels.rs): key att to_move cap1 cap2 kind best visits calls proofs black white cands\n");
    out.push_str("# cand = cell:w:flags:rank:hist:calls:st; flags 1 checked 2 hidden 4 hist 8 kept 16 unlisted 32 noflags; st P D O U\n");
    let (mut first, mut calls_all, mut calls_win) = (0u64, 0u64, 0u64);
    for k in &keys {
        let n = &map[k];
        let cs: Vec<String> = n
            .cands
            .iter()
            .map(|c| {
                let st = if c.st == b'O' && c.calls == 0 { 'U' } else { c.st as char };
                format!("{}:{}:{}:{}:{}:{}:{}", cell_name(c.cell as usize), c.w, c.flags, c.rank, c.hist, c.calls, st)
            })
            .collect();
        if n.cands.first().is_some_and(|c| c.cell == n.best) {
            first += 1;
        }
        calls_all += n.cands.iter().map(|c| c.calls).sum::<u64>();
        calls_win += n.cands.iter().filter(|c| c.cell == n.best).map(|c| c.calls).sum::<u64>();
        // the attacker is the side to move at an attacker node
        out.push_str(&format!(
            "{k:016x}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
            n.to_move,
            n.to_move,
            n.caps[0],
            n.caps[1],
            n.kind as char,
            cell_name(n.best as usize),
            n.visits,
            n.calls,
            n.proofs,
            n.stones.0,
            n.stones.1,
            cs.join(" ")
        ));
    }
    let r = std::fs::File::create(path).and_then(|mut f| f.write_all(out.as_bytes()));
    if let Err(e) = r {
        eprintln!("--dump-labels {path}: {e}");
    }
    eprintln!(
        "labels: {} attacker nodes seen, {} proven written to {path}; proven child first in the list at {} ({:.1}%); child MID calls under proven nodes {} ({} under the proven child, {:.1}%)",
        map.len(),
        keys.len(),
        first,
        100.0 * first as f64 / keys.len().max(1) as f64,
        calls_all,
        calls_win,
        100.0 * calls_win as f64 / calls_all.max(1) as f64
    );
}
