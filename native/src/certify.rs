//! The certificate emitter (`pente certify`, docs/lab/cert-format.md, plan 5f). UNTRUSTED: everything it writes is
//! checked by the independent checker (native/certcheck), so a bug here can only make a certificate fail.
//!
//! It walks the real board depth-first from the root (engine `Position`, make / undo) and writes, bottom-up, a
//! certificate that Player 1 wins:
//! * Player 1 to move: an immediate win (`P1WIN`), else the first candidate move whose subtree has no hole:
//!   when Player 2 threatens to win at once, the forced defences (blocks of Player 2's winning cells, Player 1's
//!   captures); the continuous-four solver's first move (VCF, capture threats on); the proofs files' best move
//!   (`unfold::hint`; the table only proposes moves); the shadow's move (below); the private repair table's move.
//!   With budget left, then one bounded strict df-pn repair of the position: its move (from the private table, or,
//!   when its proof stored none, the first move of the df-pn's own terminal continuous four, re-run here), walked
//!   even when it was tried before (the nodes below now find the repair's proofs). A candidate after which Player 2
//!   wins at once is refuted. No candidate: a HOLE, labelled NoMove (no source, no repair), RepairBudget (the total
//!   repair budget was spent), RepairFailed (the repair did not prove it), RepairProvedNoMove, AllRefuted, Blind, or
//!   the limit that stopped the walk.
//! * Fail-fast (`fail_fast`, on by default): while a candidate is walked with other options still pending at its
//!   Player 1 node (more candidates, more sources, a repair), and always inside templates, a Player 2 node stops at
//!   its first hole (the rest of its explicit replies become HOLE items marked `Skipped`): the candidate is lost
//!   anyway. When no candidate is hole-free, the chosen one is walked again in full (unless an ancestor is itself
//!   failing fast), so the holes of the certificate are listed completely.
//! * Shadows (plan 5c, the pass line replayed; `shadows`, on by default): at a Player 2 node X where Player 1 wins
//!   after a pass (the hints know flip(X), or its continuous-four template exists), every explicitly answered reply
//!   r gets the shadow S = flip(X), the position without r; below, S follows the walk's moves (dropped when a move
//!   is occupied there or ends S's game). At a Player 1 node the hints at S propose a move: this recovers the
//!   engine's replay steps (a pass proof replayed against every reply, dfpn.rs `pass_template_move`) when their
//!   records are missing from the files (soft stores, evictions, partial seeds). Only a proposal: the move is
//!   walked and checked like any other.
//! * Player 2 to move: EVERY empty cell is a reply. If Player 1 has winning cells W (a five or the 5th pair), the
//!   node is a P2D on d in W: every reply that captures nothing and is not d is covered by DEF (the checker's local
//!   rule); d and Player 2's capturing replies get explicit children. If W is empty, Player 1's continuous-four line
//!   after a Player 2 pass becomes a template (P2T) when it checks after a reply (tested with the checker itself);
//!   the other replies get explicit children. So VCF leaves expand naturally, and every zone-dropped reply is either
//!   covered by a template that the checker re-checks concretely or proved explicitly.
//! * Sharing: a finished hole-free subtree that is big (bytes or estimated checker plays) is written at once as its
//!   own segment (postorder, so every REF target comes first) and its exact canonical form (8 symmetries) goes into
//!   a map; a later transposition becomes a REF. Small subtrees are remembered once (bounded memo) and become a
//!   segment on their second occurrence. A subtree with a hole is never written as a segment or shared.
//! * Limits (`--max-depth`, at most certcheck's MAX_DEPTH - 1; `--seconds`; `--max-bytes`, which counts the bytes
//!   written plus the item bytes held in memory for unfinished nodes) turn the rest of the walk into HOLEs, so the
//!   file stays well-formed; holes are listed with their move paths for repair runs.
use crate::board::*;
use crate::dfpn::{Dfpn, Table};
use crate::ptree::TreeOpts;
use crate::threat::{Vcf, flip_side};
use certcheck::check::MAX_DEPTH;
use crate::unfold::{Hints, hint};
use certcheck::rules::Pos as CPos;
use certcheck::write as cw;
use std::collections::HashMap;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::{AcqRel, Relaxed}};
use std::sync::{Arc, Condvar, Mutex};
use std::time::Instant;

/// Engine cell to checker cell (19 * row + column).
pub fn to_chk(i: usize) -> u16 {
    (19 * row_of(i) + col_of(i)) as u16
}

/// Checker cell to engine cell.
pub fn from_chk(c: u16) -> usize {
    idx(c as usize % 19, c as usize / 19)
}

/// The engine position as a checker position.
pub fn to_cpos(pos: &Position) -> CPos {
    let mut p = CPos { cells: [0; 361], cap1: pos.captures[1], cap2: pos.captures[2], to_move: pos.to_move };
    for c in 0..361u16 {
        p.cells[c as usize] = pos.board[from_chk(c)];
    }
    p
}

/// `Ctx::near`: the repair failed there
const NB_FAIL: u16 = u16::MAX;

/// Emitter settings (`pente certify` options).
#[derive(Clone, Debug)]
pub struct EmitOpts {
    pub vcf_nodes: u64,
    pub vcf_depth: i32,
    /// candidate order: VCF before the files' hints (default), or after them
    pub vcf_first: bool,
    /// df-pn repair budget per position (MID calls; 0: no repairs, a census of holes)
    pub repair_nodes: u64,
    /// total repair MID calls; beyond it holes are only reported
    pub repair_total: u64,
    pub repair_bytes: usize,
    /// strict proofs files loaded into the repair table, so that repairs stop at positions proved before
    pub repair_seed: Vec<String>,
    /// use the neighbour memory
    pub near: bool,
    /// threads walking the tree together (one copy of the proofs, one file)
    pub threads: usize,
    /// the saved proofs are read in place by the repairs instead of being copied into their table: 1 the ones with
    /// a move (the hints themselves, no extra memory), 2 all of them (load the hints with `moveless`)
    pub seed_in_place: u8,
    /// use the failure memory
    pub fail_memo: bool,
    pub max_depth: usize,
    pub max_bytes: u64,
    pub seconds: f64,
    /// a hole-free subtree of at least this many bytes, or `anchor_plays` estimated checker plays, becomes a segment
    pub anchor_min: usize,
    pub anchor_plays: u64,
    pub share: bool,
    pub sym: bool,
    /// remember small subtrees once (bytes of memo at most `memo_bytes`) and anchor them on their second occurrence
    pub memo_bytes: usize,
    pub templates: bool,
    pub template_max: usize,
    /// build up to this many Player 1 candidates and keep the best (fewest holes, then fewest estimated plays)
    pub p1_tries: usize,
    /// shadow hints (the pass line replayed below explicitly answered replies)
    pub shadows: bool,
    /// the continuous-four solver's failure table: 2^vcf_bits entries (kept across the whole walk)
    pub vcf_bits: u32,
    /// fail-fast: a Player 2 node stops at its first hole while its Player 1 candidate has alternatives
    pub fail_fast: bool,
    /// forced defences as the first candidates when Player 2 threatens to win at once
    pub forced: bool,
    /// test hook: Player 1 nodes whose move path from the root starts with one of these get no candidates
    /// (immediate wins excepted): a planted hole
    pub blind: Vec<Vec<usize>>,
    /// rules 2: Player 2 may also pass, so every Player 2 node must refute the pass too
    pub passes: bool,
    /// Positions (as move lists) that other certificates prove: each becomes an ASSUME record, and the walk refers to
    /// it wherever it meets the position (any symmetry).
    pub assume: Vec<Vec<usize>>,
    pub progress: bool,
}

impl Default for EmitOpts {
    fn default() -> EmitOpts {
        EmitOpts {
            vcf_nodes: 100_000,
            vcf_depth: 20,
            vcf_first: true,
            repair_nodes: 100_000,
            repair_total: 20_000_000,
            repair_bytes: 256 << 20,
            repair_seed: Vec::new(),
            near: true,
            fail_memo: true,
            threads: 1,
            seed_in_place: 0,
            max_depth: 200,
            max_bytes: 4 << 30,
            seconds: 0.0,
            anchor_min: 1024,
            anchor_plays: 20_000,
            share: true,
            sym: true,
            memo_bytes: 64 << 20,
            templates: true,
            template_max: 4096,
            p1_tries: 1,
            shadows: true,
            vcf_bits: 20,
            fail_fast: true,
            forced: true,
            blind: Vec::new(),
            passes: false,
            assume: Vec::new(),
            progress: false,
        }
    }
}

/// One hole: why, the moves from the root to it (engine cells), its depth, the Chebyshev distance of the last
/// move to the nearest other stone, and the repair MID calls spent there.
#[derive(Clone, Debug)]
pub struct HoleRec {
    pub reason: &'static str,
    pub path: Vec<usize>,
    pub depth: usize,
    pub dist: i32,
    pub repair_mid: u64,
}

/// Player 1 move sources (`Sub::src`, `EmitStats::file_src`): immediate win, VCF, proofs file, shadow, repair (the
/// repair table's move or a move recovered from the repair's proof), forced defence.
pub const SRC_NAMES: [&str; 6] = ["win", "vcf", "file", "shadow", "repair", "forced"];

/// The `SRC_NAMES` index of a candidate source id (0 VCF, 1 files, 2 repair table, 3 shadow, 4 forced, 5 recovered).
fn src_index(s: u8) -> usize {
    match s {
        0 => 1,
        1 => 2,
        3 => 3,
        4 => 5,
        _ => 4,
    }
}

/// Counters of one emission. Most are WALK EFFORT (discarded candidates and template tries included); the
/// certificate's own composition is `file_src` here and `certcheck stats` (the census of the file).
#[derive(Clone, Debug, Default)]
pub struct EmitStats {
    pub positions: u64,
    pub p1_nodes: u64,
    pub p2_nodes: u64,
    pub p2d_nodes: u64,
    pub p2t_nodes: u64,
    pub p1win: u64,
    pub defs: u64,
    pub explicit_replies: u64,
    /// Player 1 moves returned hole-free by their node, by source (once per returned move): immediate win, VCF,
    /// proofs file, shadow (a hint at the pass line's position), repair, forced defence
    pub src_win: u64,
    pub src_vcf: u64,
    pub src_file: u64,
    pub src_shadow: u64,
    pub src_repair: u64,
    pub src_forced: u64,
    /// Player 1 moves WRITTEN in the file by source (`SRC_NAMES` order): every segment's moves, unreferenced
    /// segments of discarded candidates included, a memo's moves once per copy
    pub file_src: [u64; 6],
    /// Player 2 nodes whose explicit replies got the pass position as their shadow; shadow moves tried; shadows
    /// dropped (a move occupied in the shadow or ending its game)
    pub shadow_resets: u64,
    pub shadow_hints: u64,
    pub shadow_drops: u64,
    /// per proofs file: hints that were legal and tried
    pub file_hints: Vec<u64>,
    pub refuted: u64,
    pub failed_candidates: u64,
    pub vcf_calls: u64,
    pub vcf_nodes: u64,
    pub repair_calls: u64,
    pub repair_mid: u64,
    /// repairs not run because the same search failed at a neighbour
    pub near_skips: u64,
    /// failed positions met again and not walked again
    pub bad_skips: u64,
    pub repair_proven: u64,
    /// repairs refused because `repair_total` was spent
    pub repair_budget: u64,
    /// proven repairs whose table held no best move: moves recovered from the df-pn's terminal continuous four, and
    /// those where none was found
    pub repair_recovered: u64,
    pub repair_nomove: u64,
    /// moves walked again after a proven repair although tried before, and how many of those came back hole-free
    pub repair_rewalks: u64,
    pub repair_rewalk_ok: u64,
    /// fail-fast: Player 2 nodes cut at their first hole; chosen failing candidates walked again in full
    pub ff_cuts: u64,
    pub ff_rewalks: u64,
    /// peak item bytes held in memory for unfinished nodes (`--max-bytes` counts them)
    pub held_peak: u64,
    pub share_hits: u64,
    pub share_hits_sym: u64,
    pub memo_promotions: u64,
    pub anchors: u64,
    pub template_tries: u64,
    pub template_used: u64,
    pub template_instances: u64,
    pub template_misses: u64,
    /// holes made during the walk (discarded candidates, skipped replies and template tries included; the
    /// certificate's holes are `EmitReport::holes`)
    pub hole_events: u64,
    /// compaction after the walk (`pente certify` on a file; `certcheck::compact`): anchors no REF chain from the
    /// root reaches (segments of discarded candidates), dropped, and the bytes that saved
    pub compact_dropped: u64,
    pub compact_saved: u64,
    pub seconds: f64,
}

impl EmitStats {
    /// Adds another thread's counters.
    fn add(&mut self, o: &EmitStats) {
        self.positions += o.positions;
        self.p1_nodes += o.p1_nodes;
        self.p2_nodes += o.p2_nodes;
        self.p2d_nodes += o.p2d_nodes;
        self.p2t_nodes += o.p2t_nodes;
        self.p1win += o.p1win;
        self.defs += o.defs;
        self.explicit_replies += o.explicit_replies;
        self.src_win += o.src_win;
        self.src_vcf += o.src_vcf;
        self.src_file += o.src_file;
        self.src_shadow += o.src_shadow;
        self.src_repair += o.src_repair;
        self.src_forced += o.src_forced;
        self.shadow_resets += o.shadow_resets;
        self.shadow_hints += o.shadow_hints;
        self.shadow_drops += o.shadow_drops;
        self.refuted += o.refuted;
        self.failed_candidates += o.failed_candidates;
        self.vcf_calls += o.vcf_calls;
        self.vcf_nodes += o.vcf_nodes;
        self.repair_calls += o.repair_calls;
        self.repair_mid += o.repair_mid;
        self.near_skips += o.near_skips;
        self.bad_skips += o.bad_skips;
        self.repair_proven += o.repair_proven;
        self.repair_budget += o.repair_budget;
        self.repair_recovered += o.repair_recovered;
        self.repair_nomove += o.repair_nomove;
        self.repair_rewalks += o.repair_rewalks;
        self.repair_rewalk_ok += o.repair_rewalk_ok;
        self.ff_cuts += o.ff_cuts;
        self.ff_rewalks += o.ff_rewalks;
        self.share_hits += o.share_hits;
        self.share_hits_sym += o.share_hits_sym;
        self.memo_promotions += o.memo_promotions;
        self.anchors += o.anchors;
        self.template_tries += o.template_tries;
        self.template_used += o.template_used;
        self.template_instances += o.template_instances;
        self.template_misses += o.template_misses;
        self.hole_events += o.hole_events;
        self.compact_dropped += o.compact_dropped;
        self.compact_saved += o.compact_saved;
        self.held_peak = self.held_peak.max(o.held_peak);
        for k in 0..6 {
            self.file_src[k] += o.file_src[k];
        }
        for (a, b) in self.file_hints.iter_mut().zip(&o.file_hints) {
            *a += b;
        }
    }
}

/// What `certify` wrote.
#[derive(Clone, Debug, Default)]
pub struct EmitReport {
    pub holes: Vec<HoleRec>,
    pub stats: EmitStats,
    pub bytes: u64,
    pub segments: u64,
    /// the certificate has no hole (the root's item is hole-free and the walk was not cut short)
    pub complete: bool,
}

/// A finished subtree: its item bytes (in the walk's own frame: actual cells), the holes in it, an estimate of the
/// plays the checker makes on it, whether fail-fast cut it short, and its Player 1 moves by source.
struct Sub {
    bytes: Vec<u8>,
    holes: Vec<HoleRec>,
    plays: u64,
    truncated: bool,
    src: [u32; 6],
}

impl Sub {
    fn leaf(bytes: Vec<u8>) -> Sub {
        Sub { bytes, holes: Vec::new(), plays: 1, truncated: false, src: [0; 6] }
    }

    /// Holes other than the `Skipped` replies of a fail-fast cut.
    fn real_holes(&self) -> usize {
        self.holes.iter().filter(|h| h.reason != "Skipped").count()
    }
}

/// What one bounded repair did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Repair {
    NotRun,
    /// repairs off (`--repair-nodes 0`) or inside a template
    Off,
    /// `repair_total` spent
    Budget,
    Failed(u64),
    Proved(u64),
}

impl Repair {
    fn mid(self) -> u64 {
        match self {
            Repair::Failed(m) | Repair::Proved(m) => m,
            _ => 0,
        }
    }
}

/// How to undo one shadow step (`Ctx::shadow_push`).
enum ShadowUndo {
    /// nothing was changed
    Keep,
    /// the move was made on the shadow: undo it
    Undo,
    /// the shadow was dropped: put this one back
    Restore(Option<Position>),
}

struct Memo {
    bytes: Vec<u8>,
    pos: CPos,
    frame: u8,
    src: [u32; 6],
}

/// A map from 64-bit keys in locked parts.
struct Map64(Vec<Mutex<HashMap<u64, u16>>>);

impl Map64 {
    fn new() -> Map64 {
        Map64((0..64).map(|_| Mutex::new(HashMap::new())).collect())
    }
    fn part(&self, k: u64) -> std::sync::MutexGuard<'_, HashMap<u64, u16>> {
        self.0[(k >> 40) as usize & 63].lock().unwrap()
    }
    fn get(&self, k: u64) -> Option<u16> {
        self.part(k).get(&k).copied()
    }
    fn insert(&self, k: u64, v: u16) {
        self.part(k).insert(k, v);
    }
    fn remove(&self, k: u64) {
        self.part(k).remove(&k);
    }
}

#[derive(Default)]
struct Shard {
    anchors: HashMap<Vec<u16>, (u8, u32)>,
    memo: HashMap<Vec<u16>, Memo>,
}

/// A Player 2 node some thread is walking: other threads take its replies from the back. Nothing here is trusted:
/// the file is checked afterwards like any other.
struct Node {
    pos: Position,
    shadow: Option<Position>,
    reset: bool,
    ff: bool,
    path: Vec<usize>,
    depth: usize,
    todo: Vec<usize>,
    /// a reply nobody has taken yet
    free: Vec<AtomicBool>,
    results: Mutex<Vec<Option<Sub>>>,
    ready: Condvar,
    /// a reply without an answer was found (fail-fast nodes: the rest need not be walked)
    failed: AtomicBool,
    closed: AtomicBool,
    /// the node whose reply the walking thread had taken
    parent: Option<Arc<Node>>,
}

impl Node {
    fn claim(&self, k: usize) -> bool {
        self.free[k].load(Relaxed) && self.free[k].swap(false, AcqRel)
    }
    /// Whether nobody needs this node any more.
    fn dead(&self) -> bool {
        self.closed.load(Relaxed) || self.parent.as_ref().is_some_and(|p| p.dead())
    }
}

/// What the threads of one walk share.
struct Shared<'a> {
    w: Mutex<cw::Writer<&'a mut (dyn Write + Send)>>,
    bytes: AtomicU64,
    segments: AtomicU64,
    positions: AtomicU64,
    shards: Vec<Mutex<Shard>>,
    memo_used: AtomicUsize,
    /// neighbour memory: the key of a hard Player 1 node without one Player 2 stone -> the move that worked there
    /// (or `NB_FAIL`: its repair failed). Positions that differ in one far stone usually have the same answer.
    near: Map64,
    /// failure memory: Player 1 nodes whose walk failed (table key -> the repair table's move there at the time).
    /// Without it a failing line is walked again for every candidate of every ancestor.
    bad: Map64,
    /// Player 2 nodes whose walk failed (table key -> the reply that had no answer): tried first the next time
    bad2: Map64,
    io_error: Mutex<Option<std::io::Error>>,
    open: Mutex<Vec<Arc<Node>>>,
    /// threads that may still start work (a thread waiting for another one's result gives its place away)
    places: Mutex<usize>,
    place: Condvar,
    done: AtomicBool,
}

impl Shared<'_> {
    fn shard(&self, form: &[u16]) -> std::sync::MutexGuard<'_, Shard> {
        let h = form.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &x| (h ^ x as u64).wrapping_mul(0x100_0000_01b3));
        self.shards[(h >> 32) as usize % self.shards.len()].lock().unwrap()
    }
    fn enter(&self) {
        let mut p = self.places.lock().unwrap();
        while *p == 0 {
            p = self.place.wait(p).unwrap();
        }
        *p -= 1;
    }
    fn leave(&self) {
        *self.places.lock().unwrap() += 1;
        self.place.notify_one();
    }
    /// A reply for an idle thread: of the shallowest open node, the last one not taken.
    fn take(&self) -> Option<(Arc<Node>, usize)> {
        let open = self.open.lock().unwrap();
        let mut ns: Vec<&Arc<Node>> = open.iter().filter(|n| !n.failed.load(Relaxed)).collect();
        ns.sort_by_key(|n| n.depth);
        for n in ns {
            if n.dead() {
                continue;
            }
            for k in (0..n.todo.len()).rev() {
                if n.claim(k) {
                    return Some((n.clone(), k));
                }
            }
        }
        None
    }
}

/// Player 2 nodes deeper than this are walked by one thread.
const SHARE_DEPTH: usize = 24;

struct Ctx<'a, 'w> {
    sh: &'a Shared<'w>,
    /// the node whose reply this thread has taken
    task: Option<Arc<Node>>,
    main: bool,
    o: &'a EmitOpts,
    hints: &'a [Hints],
    vcf: Vcf,
    repair: Option<Arc<Table>>,
    last_move: Option<usize>,
    /// the repair solver, kept between repairs; it borrows `repair_leak`'s table
    repair_df: Option<Box<Dfpn<'static>>>,
    /// address of the boxed table `repair_df` borrows (0: none); freed when the walk ends (`Drop`), so a process that
    /// writes many certificates (`certify --batch`) does not keep one repair table per walk
    repair_leak: usize,
    repair_hints: Option<Hints>,
    /// the shadow of the current node (None: no pass line known here); make / undo kept in step with the walk
    shadow: Option<Position>,
    path: Vec<usize>,
    stats: EmitStats,
    t0: Instant,
    last_progress: Instant,
    stop: Option<&'static str>,
    template_depth: u32,
    compose: [[u8; 8]; 8],
    inv: [u8; 8],
    /// fail-fast for the subtree being walked (set per Player 1 candidate, inherited down)
    ff: bool,
    /// item bytes held in memory by unfinished Player 2 nodes
    held: u64,
}

/// The symmetry maps in checker cells, from the engine's tables: `sym[s][c]`.
fn engine_syms() -> [[u16; 361]; 8] {
    let t = tables();
    let mut m = [[0u16; 361]; 8];
    for s in 0..8 {
        for c in 0..361u16 {
            m[s][c as usize] = to_chk(t.sym[s][from_chk(c)] as usize);
        }
    }
    m
}

fn sym_tables() -> ([[u8; 8]; 8], [u8; 8]) {
    let m = engine_syms();
    let mut compose = [[0u8; 8]; 8];
    let mut inv = [0u8; 8];
    for a in 0..8 {
        for b in 0..8 {
            for t in 0..8 {
                if (0..361).all(|c| m[t][c] == m[a][m[b][c] as usize]) {
                    compose[a][b] = t as u8;
                }
            }
        }
        for t in 0..8 {
            if (0..361).all(|c| m[t][m[a][c] as usize] as usize == c) {
                inv[a] = t as u8;
            }
        }
    }
    (compose, inv)
}

thread_local! {
    static SYMS: [[u16; 361]; 8] = engine_syms();
}

/// The exact canonical form of a position over the given symmetries ([to_move, cap1, cap2, n1, sorted Player 1
/// cells, sorted Player 2 cells] in checker cells, the lexicographic minimum) and the smallest symmetry giving it.
fn canon(pos: &Position, all: bool) -> (Vec<u16>, u8) {
    SYMS.with(|m| {
        let mut best: Option<(Vec<u16>, u8)> = None;
        let mut p1 = Vec::with_capacity(pos.n_stones);
        let mut p2 = Vec::with_capacity(pos.n_stones);
        for s in 0..if all { 8 } else { 1 } {
            p1.clear();
            p2.clear();
            for k in 0..pos.n_stones {
                let c = pos.stones[k] as usize;
                let v = m[s][to_chk(c) as usize];
                if pos.board[c] == 1 { p1.push(v) } else { p2.push(v) }
            }
            p1.sort_unstable();
            p2.sort_unstable();
            let mut f = Vec::with_capacity(4 + p1.len() + p2.len());
            f.extend_from_slice(&[pos.to_move as u16, pos.captures[1] as u16, pos.captures[2] as u16, p1.len() as u16]);
            f.extend_from_slice(&p1);
            f.extend_from_slice(&p2);
            if best.as_ref().is_none_or(|(b, _)| f < *b) {
                best = Some((f, s as u8));
            }
        }
        best.unwrap()
    })
}

/// The cells (engine) where p wins at once, by make: five cells, and every capture cell (several pairs at once can
/// reach the 5th from any count; `winning_move` looks at captures only from 4 pairs, the checker at every count).
/// p need not be the side to move (the side is flipped for the test).
fn win_cells(pos: &mut Position, p: u8) -> Vec<usize> {
    let mut cand: Vec<u16> = Vec::new();
    pos.five_cells(p, &mut cand);
    pos.capture_moves(p, &mut cand);
    cand.sort_unstable();
    cand.dedup();
    let flip = pos.to_move != p;
    if flip {
        flip_side(pos);
    }
    let mut out = Vec::new();
    for &c in &cand {
        let c = c as usize;
        if pos.board[c] != EMPTY {
            continue;
        }
        pos.make(c);
        if pos.winner == p {
            out.push(c);
        }
        pos.undo();
    }
    if flip {
        flip_side(pos);
    }
    out.sort_by_key(|&c| to_chk(c));
    out
}

/// Whether p can win at once.
fn wins_now(pos: &mut Position, p: u8) -> bool {
    let mut cand: Vec<u16> = Vec::new();
    pos.five_cells(p, &mut cand);
    if !cand.is_empty() {
        return true;
    }
    // a capture win: the 5th pair, possibly several pairs at once (checked by make, as the checker would)
    let mut caps: Vec<u16> = Vec::new();
    pos.capture_moves(p, &mut caps);
    if caps.is_empty() {
        return false;
    }
    !win_cells(pos, p).is_empty()
}

fn hole_bytes() -> Vec<u8> {
    let mut b = Vec::new();
    cw::push_hole(&mut b);
    b
}

/// Chebyshev distance from the last move of `path` to the nearest other stone on `pos` (99 if none).
fn last_dist(pos: &Position, path: &[usize]) -> i32 {
    let Some(&m) = path.last() else { return 99 };
    let mut d = 99;
    for k in 0..pos.n_stones {
        let c = pos.stones[k] as usize;
        if c != m {
            d = d.min(cheb(c, m));
        }
    }
    d
}

impl Drop for Ctx<'_, '_> {
    fn drop(&mut self) {
        // the repair solver borrows the boxed table: drop it first, then the table
        self.repair_df = None;
        if self.repair_leak != 0 {
            // SAFETY: made by Box::into_raw in `repair_run`, freed only here, and nothing borrows it any more
            unsafe { drop(Box::from_raw(self.repair_leak as *mut Arc<Table>)) };
            self.repair_leak = 0;
        }
    }
}

impl Ctx<'_, '_> {
    fn hole(&mut self, pos: &Position, reason: &'static str, depth: usize, repair_mid: u64) -> Sub {
        self.stats.hole_events += 1;
        let h = HoleRec { reason, path: self.path.clone(), depth, dist: last_dist(pos, &self.path), repair_mid };
        Sub { holes: vec![h], ..Sub::leaf(hole_bytes()) }
    }

    /// A reply r (not made) that a fail-fast cut leaves unwalked: a HOLE item, listed as `Skipped`.
    fn skipped(&mut self, pos: &Position, r: usize, depth: usize) -> Sub {
        self.path.push(r);
        let s = self.hole(pos, "Skipped", depth, 0);
        self.path.pop();
        s
    }

    fn check_limits(&mut self) {
        if self.stop.is_some() {
            return;
        }
        if self.task.as_ref().is_some_and(|t| t.dead()) || (!self.main && self.sh.done.load(Relaxed)) {
            self.stop = Some("Closed");
            return;
        }
        if self.o.seconds > 0.0 && self.t0.elapsed().as_secs_f64() > self.o.seconds {
            self.stop = Some("Time");
        } else if self.sh.bytes.load(Relaxed) + self.held > self.o.max_bytes {
            self.stop = Some("Cap");
        }
        if self.main && self.o.progress && self.last_progress.elapsed().as_secs_f64() >= 30.0 {
            self.last_progress = Instant::now();
            eprintln!(
                "[{:8.1} s] certify: {} positions, {} segments, {} bytes written, {} held, {} hole events (discarded candidates included), depth {}, line {}",
                self.t0.elapsed().as_secs_f64(),
                self.sh.positions.load(Relaxed),
                self.sh.segments.load(Relaxed),
                self.sh.bytes.load(Relaxed),
                self.held,
                self.stats.hole_events,
                self.path.len(),
                self.path.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
            );
        }
    }

    fn hold(&mut self, n: usize) {
        self.held += n as u64;
        self.stats.held_peak = self.stats.held_peak.max(self.held);
    }

    fn write_segment(&mut self, pos: &CPos, bytes: &[u8], src: &[u32; 6]) -> u32 {
        let res = {
            let mut w = self.sh.w.lock().unwrap();
            let res = w.segment(pos, bytes);
            self.sh.bytes.store(w.bytes, Relaxed);
            self.sh.segments.store(w.segments, Relaxed);
            res
        };
        match res {
            Ok(i) => {
                self.stats.anchors += 1;
                for k in 0..6 {
                    self.stats.file_src[k] += src[k] as u64;
                }
                i
            }
            Err(e) => {
                self.sh.io_error.lock().unwrap().get_or_insert(e);
                self.stop = Some("Io");
                0
            }
        }
    }

    fn ref_sub(&self, s: u8, t: u32) -> Sub {
        let mut b = Vec::with_capacity(6);
        cw::push_ref(&mut b, s, t);
        Sub::leaf(b)
    }

    /// The item proving P1Wins at `pos` (either side to move).
    fn emit(&mut self, pos: &mut Position, depth: usize) -> Sub {
        self.stats.positions += 1;
        self.sh.positions.fetch_add(1, Relaxed);
        self.check_limits();
        let sharing = self.o.share && self.template_depth == 0 && depth > 0;
        let key = if sharing { Some(canon(pos, self.o.sym)) } else { None };
        if let Some((form, tq)) = &key {
            let hit = self.sh.shard(form).anchors.get(form).copied();
            if let Some((ta, a)) = hit {
                let s = self.compose[self.inv[ta as usize] as usize][*tq as usize];
                self.stats.share_hits += 1;
                if s != 0 {
                    self.stats.share_hits_sym += 1;
                }
                return self.ref_sub(s, a);
            }
            let m = self.sh.shard(form).memo.remove(form);
            if let Some(m) = m {
                self.sh.memo_used.fetch_sub(m.bytes.len() + 400, Relaxed);
                let a = self.write_segment(&m.pos, &m.bytes, &m.src);
                self.sh.shard(form).anchors.insert(form.clone(), (m.frame, a));
                self.stats.memo_promotions += 1;
                let s = self.compose[self.inv[m.frame as usize] as usize][*tq as usize];
                if s != 0 {
                    self.stats.share_hits_sym += 1;
                }
                self.stats.share_hits += 1;
                return self.ref_sub(s, a);
            }
        }
        if let Some(why) = self.stop {
            return self.hole(pos, why, depth, 0);
        }
        if depth > self.o.max_depth {
            return self.hole(pos, "Depth", depth, 0);
        }
        let sub = if pos.to_move == 1 { self.p1(pos, depth) } else { self.p2(pos, depth) };
        if let Some((form, tq)) = key {
            if sub.holes.is_empty() {
                if sub.bytes.len() >= self.o.anchor_min || sub.plays >= self.o.anchor_plays {
                    let cp = to_cpos(pos);
                    let a = self.write_segment(&cp, &sub.bytes, &sub.src);
                    self.sh.shard(&form).anchors.insert(form, (tq, a));
                    return self.ref_sub(0, a);
                }
                let cost = sub.bytes.len() + 400;
                if self.o.memo_bytes > 0 && sub.bytes.len() >= 8 && self.sh.memo_used.load(Relaxed) + cost <= self.o.memo_bytes {
                    self.sh.memo_used.fetch_add(cost, Relaxed);
                    let old = self.sh.shard(&form).memo.insert(form, Memo { bytes: sub.bytes.clone(), pos: to_cpos(pos), frame: tq, src: sub.src });
                    if let Some(m) = old {
                        self.sh.memo_used.fetch_sub(m.bytes.len() + 400, Relaxed);
                    }
                }
            }
        }
        sub
    }

    fn blind(&self) -> bool {
        self.o.blind.iter().any(|b| self.path.len() >= b.len() && self.path[..b.len()] == b[..])
    }

    /// Candidate Player 1 moves of one source (0 VCF, 1 files, 2 repair table, 3 the hints at the shadow, 4 forced
    /// defences), legal, not in `tried`.
    fn candidates(&mut self, pos: &mut Position, src: u8, tried: &[usize]) -> Vec<(usize, u8, usize)> {
        let mut out = Vec::new();
        match src {
            0 => {
                if self.o.vcf_nodes == 0 {
                    return out;
                }
                self.stats.vcf_calls += 1;
                let r = self.vcf.solve(pos, self.o.vcf_depth);
                self.stats.vcf_nodes += self.vcf.nodes;
                if let Some(line) = r {
                    if let Some(&m) = line.first() {
                        out.push((m, 0, 0));
                    }
                }
            }
            1 => {
                if self.template_depth > 0 {
                    return out;
                }
                for (k, h) in self.hints.iter().enumerate() {
                    if let Some(m) = hint(h, pos, 1) {
                        out.push((m, 1, k));
                    }
                }
            }
            3 => {
                if self.template_depth > 0 {
                    return out;
                }
                if let Some(s) = self.shadow.as_ref() {
                    for (k, h) in self.hints.iter().enumerate() {
                        if let Some(m) = hint(h, s, 1) {
                            out.push((m, 3, k));
                        }
                    }
                    if let Some(h) = &self.repair_hints {
                        if let Some(m) = hint(h, s, 1) {
                            out.push((m, 3, usize::MAX));
                        }
                    }
                }
            }
            4 => {
                // Player 2 threatens to win at once: block its winning cells, or capture (a capture that does not
                // break the threat is refuted by the test after the move)
                let mut c = win_cells(pos, 2);
                let mut caps: Vec<u16> = Vec::new();
                pos.capture_moves(1, &mut caps);
                for x in caps {
                    if !c.contains(&(x as usize)) {
                        c.push(x as usize);
                    }
                }
                for m in c {
                    out.push((m, 4, 0));
                }
            }
            7 => {
                // a top file's root (`--assume` names the child): every move into an assumed position, so the top
                // needs no file's proof of its own root (17 Dec: N12 unit 353, whose root no proofs file held)
                let empties: Vec<usize> = (0..361u16).map(from_chk).filter(|&c| pos.board[c] == EMPTY).collect();
                for m in empties {
                    if !pos.is_legal(m) {
                        continue;
                    }
                    pos.make(m);
                    let hit = pos.winner == 0 && {
                        let (form, _) = canon(pos, self.o.sym);
                        self.sh.shard(&form).anchors.contains_key(&form)
                    };
                    pos.undo();
                    if hit {
                        out.push((m, 7, 0));
                    }
                }
            }
            _ => {
                if let Some(h) = &self.repair_hints {
                    if let Some(m) = hint(h, pos, 1) {
                        out.push((m, 2, 0));
                    }
                }
            }
        }
        out.retain(|&(m, _, _)| !tried.contains(&m) && pos.is_legal(m));
        out
    }

    /// The shadow follows move m of the walk (either side): made on the shadow when m is empty there and does not end
    /// its game, else the shadow is dropped for the subtree. Undo with `shadow_pop`. Template walks leave it alone.
    fn shadow_push(&mut self, m: usize) -> ShadowUndo {
        if self.template_depth > 0 {
            return ShadowUndo::Keep;
        }
        let Some(s) = self.shadow.as_mut() else { return ShadowUndo::Keep };
        if s.winner == 0 && s.board[m] == EMPTY && s.is_legal(m) {
            s.make(m);
            if s.winner == 0 {
                return ShadowUndo::Undo;
            }
            s.undo();
        }
        self.stats.shadow_drops += 1;
        ShadowUndo::Restore(self.shadow.take())
    }

    fn shadow_pop(&mut self, u: ShadowUndo) {
        match u {
            ShadowUndo::Keep => {}
            ShadowUndo::Undo => {
                if let Some(s) = self.shadow.as_mut() {
                    s.undo();
                }
            }
            ShadowUndo::Restore(old) => self.shadow = old,
        }
    }

    /// Whether some hints (files or the repair table) prove the pass position flip(pos) for Player 1.
    fn pass_hint(&self, pos: &mut Position) -> bool {
        flip_side(pos);
        let h = self.hints.iter().chain(self.repair_hints.as_ref()).any(|h| hint(h, pos, 1).is_some());
        flip_side(pos);
        h
    }

    /// The keys of `pos` without each one of Player 2's far stones (4 or more points from every other stone).
    fn near_keys(pos: &Position) -> Vec<u64> {
        // splitmix64 of the cell and colour: these keys only pick what to try first
        let z = |x: u64| {
            let mut x = x.wrapping_mul(0x9E37_79B9_7F4A_7C15).wrapping_add(0x1234_5678_9ABC_DEF1);
            x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            x ^ (x >> 31)
        };
        let mut h = z(4000 + pos.captures[1] as u64) ^ z(5000 + pos.captures[2] as u64);
        let st: Vec<(usize, u8)> = (0..pos.n_stones).map(|k| pos.stones[k] as usize).map(|c| (c, pos.board[c])).collect();
        for &(c, v) in &st {
            h ^= z(c as u64 * 2 + v as u64);
        }
        let far = |c: usize| {
            st.iter().all(|&(d, _)| {
                d == c || row_of(c).abs_diff(row_of(d)).max(col_of(c).abs_diff(col_of(d))) >= 4
            })
        };
        st.iter().filter(|&&(c, v)| v == 2 && far(c)).map(|&(c, _)| h ^ z(c as u64 * 2 + 2)).collect()
    }

    /// Whether a repair could still run at this node.
    fn repair_possible(&self) -> bool {
        self.o.repair_nodes > 0 && self.template_depth == 0 && self.stats.repair_mid < self.o.repair_total
    }

    /// A bounded strict df-pn repair of `pos` (Player 1 to move) into the private table.
    fn repair_run(&mut self, pos: &mut Position) -> Repair {
        if self.o.repair_nodes == 0 || self.template_depth > 0 {
            return Repair::Off;
        }
        if self.stats.repair_mid >= self.o.repair_total {
            self.stats.repair_budget += 1;
            return Repair::Budget;
        }
        let Some(table) = self.repair.clone() else { return Repair::Off };
        let d = match &mut self.repair_df {
            Some(d) => d,
            None => {
                // one table per walk; the solver borrows it until the walk ends, when `Drop` frees both in order
                let p = Box::into_raw(Box::new(table));
                self.repair_leak = p as usize;
                // SAFETY: `p` stays valid until `Drop for Ctx` frees it, after `repair_df` (its only borrower) is gone
                let st: &'static Arc<Table> = unsafe { &*p };
                self.repair_df.insert(Box::new(Dfpn::new(st, 1, TreeOpts::default().job)))
            }
        };
        if d.mcache_len() > 200_000 {
            d.clear_caches(true, false);
        }
        let mid0 = d.stats.mid_calls;
        d.limit = mid0 + self.o.repair_nodes.min(self.o.repair_total - self.stats.repair_mid);
        let r = d.solve(pos);
        let mid = d.stats.mid_calls - mid0;
        self.stats.repair_calls += 1;
        self.stats.repair_mid += mid;
        if r == Some(true) {
            self.stats.repair_proven += 1;
            Repair::Proved(mid)
        } else {
            Repair::Failed(mid)
        }
    }

    /// A move at a position the repair proved but whose table entry holds no best move: the df-pn's terminal test
    /// proved it with its own continuous-four search and stored the proof move-less (dfpn.rs `terminal_inner`,
    /// `put(.., NOMOVE)`), or met such an entry left by an earlier repair. That search runs again here with the job's
    /// own settings (budget, depth, capture options), then by iterative deepening on a larger budget; the line's first
    /// move is the candidate (walked and checked like any other).
    fn recover_move(&mut self, pos: &mut Position) -> Option<usize> {
        let job = TreeOpts::default().job;
        let mut v = Vcf::with_bits(job.probe_nodes.max(1), 16).with_capture_threats(job.capture_threats).with_capture_opens(job.capture_opens);
        if let Some(m) = v.solve(pos, job.vcf_depth).and_then(|l| l.first().copied()) {
            return Some(m);
        }
        v.limit = (job.probe_nodes * 20).max(100_000);
        for d in 1..=job.vcf_depth.max(self.o.vcf_depth) {
            if let Some(m) = v.solve(pos, d).and_then(|l| l.first().copied()) {
                return Some(m);
            }
        }
        None
    }

    /// A move at a position the shared repair table holds proven without one that `recover_move` cannot rebuild (a
    /// replay or hinted leaf proved it): the same bounded df-pn in a small table of its own, which starts with no
    /// such entries, so its root keeps the move it proved with.
    fn fresh_repair(&mut self, pos: &mut Position) -> Option<usize> {
        if self.o.repair_nodes == 0 || self.stats.repair_mid >= self.o.repair_total {
            return None;
        }
        let t = Arc::new(Table::with_bytes(64 << 20));
        let mut d = Dfpn::new(&t, 1, TreeOpts::default().job);
        d.limit = self.o.repair_nodes;
        let r = d.solve(pos);
        self.stats.repair_mid += d.stats.mid_calls;
        drop(d);
        if r != Some(true) {
            return None;
        }
        hint(&Hints::Table(t), pos, 1).or_else(|| self.recover_move(pos))
    }

    /// Walks Player 1's move m at `pos` with fail-fast `ff` for its subtree. None: refuted (the move ends the game or
    /// Player 2 then wins at once).
    fn try_move(&mut self, pos: &mut Position, depth: usize, m: usize, s: u8, ff: bool) -> Option<Sub> {
        pos.make(m);
        self.path.push(m);
        if pos.winner != 0 || wins_now(pos, 2) {
            self.path.pop();
            pos.undo();
            self.stats.refuted += 1;
            return None;
        }
        let su = self.shadow_push(m);
        let saved = self.ff;
        self.ff = ff && self.o.fail_fast;
        let child = self.emit(pos, depth + 1);
        self.ff = saved;
        self.shadow_pop(su);
        self.path.pop();
        pos.undo();
        let mut b = Vec::with_capacity(2 + child.bytes.len());
        cw::push_p1(&mut b, to_chk(m));
        b.extend_from_slice(&child.bytes);
        let mut src = child.src;
        src[src_index(s)] += 1;
        Some(Sub { bytes: b, holes: child.holes, plays: child.plays + 1, truncated: child.truncated, src })
    }

    /// The move a Player 1 node returns: counted once by its source when hole-free.
    fn returned(&mut self, sub: Sub, s: u8) -> Sub {
        if sub.holes.is_empty() {
            match src_index(s) {
                1 => self.stats.src_vcf += 1,
                2 => self.stats.src_file += 1,
                3 => self.stats.src_shadow += 1,
                5 => self.stats.src_forced += 1,
                _ => self.stats.src_repair += 1,
            }
        }
        sub
    }

    /// The repair table's move at `pos`, as the failure memory records it (`NB_FAIL`: none).
    fn repair_move(&self, pos: &Position) -> u16 {
        self.repair_hints.as_ref().and_then(|h| h.best(crate::dfpn::table_key(pos, 1))).unwrap_or(NB_FAIL)
    }

    fn p1(&mut self, pos: &mut Position, depth: usize) -> Sub {
        if self.template_depth > 0 || !self.o.fail_memo || self.stop.is_some() {
            return self.p1_near(pos, depth);
        }
        let k = crate::dfpn::table_key(pos, 1);
        // only where an ancestor has other moves to try; a repair since then may have found another move here
        if self.ff && self.sh.bad.get(k).is_some_and(|m| m == self.repair_move(pos)) {
            self.stats.bad_skips += 1;
            let mut s = self.hole(pos, "KnownBad", depth, 0);
            s.truncated = true;
            return s;
        }
        let sub = self.p1_near(pos, depth);
        if self.stop.is_none() {
            if sub.holes.is_empty() {
                self.sh.bad.remove(k);
            } else {
                let m = self.repair_move(pos);
                self.sh.bad.insert(k, m);
            }
        }
        sub
    }

    fn p1_near(&mut self, pos: &mut Position, depth: usize) -> Sub {
        if self.template_depth > 0 || !self.o.near || self.stop.is_some() || !win_cells(pos, 1).is_empty() {
            return self.p1_walk(pos, depth, None);
        }
        let keys = Self::near_keys(pos);
        let mut known = None;
        for k in &keys {
            match self.sh.near.get(*k) {
                Some(NB_FAIL) if known.is_none() => known = Some(NB_FAIL),
                Some(m) if m != NB_FAIL && pos.is_legal(m as usize) => {
                    known = Some(m);
                    break;
                }
                _ => {}
            }
        }
        let (f0, m0) = (self.stats.hole_events, self.stats.repair_mid);
        let sub = self.p1_walk(pos, depth, known);
        if self.stop.is_none() && !keys.is_empty() && (self.stats.hole_events > f0 || self.stats.repair_mid > m0 + 3000) {
            // an expensive node: remember its answer (an item that starts with Player 1's move), or that it failed
            let v = if !sub.holes.is_empty() { Some(NB_FAIL) } else { self.last_move.filter(|_| sub.bytes.len() > 2).map(|m| m as u16) };
            if let Some(v) = v {
                for k in keys {
                    if v != NB_FAIL || self.sh.near.get(k).is_none() {
                        self.sh.near.insert(k, v);
                    }
                }
            }
        }
        sub
    }

    fn p1_walk(&mut self, pos: &mut Position, depth: usize, known: Option<u16>) -> Sub {
        self.stats.p1_nodes += 1;
        let wins = win_cells(pos, 1);
        if let Some(&m) = wins.first() {
            self.stats.p1win += 1;
            self.stats.src_win += 1;
            let mut b = Vec::with_capacity(2);
            cw::push_p1win(&mut b, to_chk(m));
            let mut sub = Sub::leaf(b);
            sub.src[0] = 1;
            return sub;
        }
        if self.blind() {
            return self.hole(pos, "Blind", depth, 0);
        }
        let inherited = self.ff;
        let mut order: Vec<u8> = Vec::with_capacity(5);
        if self.o.forced && wins_now(pos, 2) {
            order.push(4);
        }
        order.extend_from_slice(if self.o.vcf_first || self.template_depth > 0 { &[0, 1, 3, 2] } else { &[1, 3, 0, 2] });
        if depth == 0 && self.template_depth == 0 && !self.o.assume.is_empty() {
            order.insert(0, 7);
        }
        if known.is_some_and(|m| m != NB_FAIL) {
            // the neighbour's move after the files' own: first, it leads away from the saved proof
            let at = order.iter().position(|&s| s == 1).map_or(0, |i| i + 1);
            order.insert(at, 6);
        }
        let mut tried: Vec<usize> = Vec::new();
        let mut refuted: Vec<usize> = Vec::new();
        // the best candidate so far: (subtree, source id, move); by real holes, then estimated plays (ties: the first)
        let mut best: Option<(Sub, u8, usize)> = None;
        let better = |sub: &Sub, best: &Option<(Sub, u8, usize)>| match best {
            None => true,
            Some((b, _, _)) => (sub.real_holes(), sub.plays) < (b.real_holes(), b.plays),
        };
        let mut built = 0usize;
        let mut refuted_all = true;
        let max_tries = self.o.p1_tries.max(1);
        'src: for (si, &src) in order.iter().enumerate() {
            if self.stop.is_some() {
                break;
            }
            if (src == 2 || src == 3) && self.template_depth > 0 {
                continue;
            }
            let cands = if src == 6 { vec![(known.unwrap() as usize, 1, 0)] } else { self.candidates(pos, src, &tried) };
            for (ci, &(m, s, k)) in cands.iter().enumerate() {
                if tried.contains(&m) {
                    continue;
                }
                tried.push(m);
                if s == 1 {
                    if self.stats.file_hints.len() <= k {
                        self.stats.file_hints.resize(k + 1, 0);
                    }
                    self.stats.file_hints[k] += 1;
                }
                if s == 3 {
                    self.stats.shadow_hints += 1;
                }
                // other options still pending here: this candidate may fail fast
                let pending = ci + 1 < cands.len() || si + 1 < order.len() || self.repair_possible();
                let Some(sub) = self.try_move(pos, depth, m, s, inherited || pending) else {
                    refuted.push(m);
                    continue;
                };
                refuted_all = false;
                built += 1;
                let ok = sub.holes.is_empty();
                if !ok {
                    self.stats.failed_candidates += 1;
                }
                if better(&sub, &best) {
                    best = Some((sub, s, m));
                }
                if ok && built >= max_tries {
                    let (b, s, m) = best.unwrap();
                    self.last_move = Some(m);
                    return self.returned(b, s);
                }
                if self.stop.is_some() {
                    break 'src;
                }
            }
        }
        let mut repair = Repair::NotRun;
        if !best.as_ref().is_some_and(|b| b.0.holes.is_empty()) && self.stop.is_none() {
            // no hole-free candidate: one bounded repair here, then its move, walked even if tried before (the nodes
            // below now find the repair's proofs in the private table); a proof stored without a move gets the move
            // of the df-pn's own terminal continuous four
            // the same search failed next door, and an ancestor has other moves to try: do not repeat it
            repair = if inherited && known == Some(NB_FAIL) { self.stats.near_skips += 1; Repair::NotRun } else { self.repair_run(pos) };
            if let Repair::Proved(_) = repair {
                let mut cands = self.candidates(pos, 2, &[]);
                if cands.is_empty() {
                    match self.recover_move(pos).or_else(|| self.fresh_repair(pos)) {
                        Some(m) if pos.is_legal(m) => {
                            self.stats.repair_recovered += 1;
                            cands.push((m, 5, 0));
                        }
                        _ => self.stats.repair_nomove += 1,
                    }
                }
                for (m, s, _) in cands {
                    if refuted.contains(&m) || self.stop.is_some() {
                        continue;
                    }
                    let again = tried.contains(&m);
                    if again {
                        self.stats.repair_rewalks += 1;
                    } else {
                        tried.push(m);
                    }
                    let Some(sub) = self.try_move(pos, depth, m, s, inherited) else {
                        refuted.push(m);
                        continue;
                    };
                    refuted_all = false;
                    let ok = sub.holes.is_empty();
                    if again && ok {
                        self.stats.repair_rewalk_ok += 1;
                    }
                    if !ok {
                        self.stats.failed_candidates += 1;
                    }
                    if ok || better(&sub, &best) {
                        best = Some((sub, s, m));
                    }
                }
            }
        }
        match best {
            Some((sub, s, m)) => {
                self.last_move = Some(m);
                // a fail-fast cut chosen as the answer: walked again in full, so its holes are all listed (an
                // ancestor failing fast discards it anyway)
                if sub.truncated && !inherited && self.stop.is_none() {
                    self.stats.ff_rewalks += 1;
                    if let Some(full) = self.try_move(pos, depth, m, s, false) {
                        return self.returned(full, s);
                    }
                }
                self.returned(sub, s)
            }
            None => {
                let why = if let Some(st) = self.stop {
                    st
                } else if !tried.is_empty() && refuted_all {
                    "AllRefuted"
                } else {
                    match repair {
                        Repair::NotRun | Repair::Off => "NoMove",
                        Repair::Budget => "RepairBudget",
                        Repair::Failed(_) => "RepairFailed",
                        Repair::Proved(_) => "RepairProvedNoMove",
                    }
                };
                self.hole(pos, why, depth, repair.mid())
            }
        }
    }

    /// The explicit child after Player 2's reply r (made by the caller): an immediate win, or the walk.
    fn reply_child(&mut self, pos: &mut Position, depth: usize) -> Sub {
        if let Some(&m) = win_cells(pos, 1).first() {
            self.stats.p1win += 1;
            self.stats.src_win += 1;
            self.stats.positions += 1;
            let mut b = Vec::with_capacity(2);
            cw::push_p1win(&mut b, to_chk(m));
            let mut sub = Sub::leaf(b);
            sub.src[0] = 1;
            return sub;
        }
        self.emit(pos, depth)
    }

    /// Rules 2: the item after Player 2's pass at `pos` (a node without a default). The board is unchanged, so the
    /// shadow (the pass position itself) has nothing to add. Holes below keep the node's path: the pass has no cell.
    fn pass_child(&mut self, pos: &mut Position, depth: usize) -> Sub {
        let shadow = self.shadow.take();
        flip_side(pos);
        let mut ch = self.reply_child(pos, depth);
        flip_side(pos);
        self.shadow = shadow;
        for h in &mut ch.holes {
            h.reason = "AfterPass";
        }
        ch
    }

    /// Player 1's continuous-four line after a Player 2 pass at `pos`, as a self-contained item (no REFs), if it is
    /// hole-free and small (walked failing fast: a template with a hole is not used).
    fn template(&mut self, pos: &mut Position, depth: usize) -> Option<Sub> {
        if !self.o.templates || self.template_depth >= 2 || self.o.vcf_nodes == 0 {
            return None;
        }
        self.stats.template_tries += 1;
        flip_side(pos);
        self.template_depth += 1;
        let saved = self.ff;
        self.ff = self.o.fail_fast;
        let sub = if pos.winner == 0 && !wins_now(pos, 2) { Some(self.emit(pos, depth + 1)) } else { None };
        self.ff = saved;
        self.template_depth -= 1;
        flip_side(pos);
        let sub = sub?;
        if !sub.holes.is_empty() || sub.bytes.len() > self.o.template_max {
            return None;
        }
        Some(sub)
    }

    /// The item after Player 2's reply r at `pos`.
    fn one_reply(&mut self, pos: &mut Position, r: usize, depth: usize, reset: bool) -> Sub {
        let su = if reset { ShadowUndo::Keep } else { self.shadow_push(r) };
        pos.make(r);
        self.path.push(r);
        let ch = self.reply_child(pos, depth + 1);
        self.path.pop();
        pos.undo();
        self.shadow_pop(su);
        self.stats.explicit_replies += 1;
        ch
    }

    /// The items after the replies `todo` at `pos`, in order; other threads take replies from the back. Fail-fast:
    /// after the first hole the remaining replies are not walked.
    #[allow(clippy::too_many_arguments)]
    fn replies(&mut self, pos: &mut Position, todo: Vec<usize>, depth: usize, reset: bool, k2: Option<u64>, cut: &mut bool, truncated: &mut bool) -> Vec<(usize, Sub)> {
        let n = todo.len();
        let mut res: Vec<Option<Sub>> = (0..n).map(|_| None).collect();
        let node = (self.o.threads > 1 && self.template_depth == 0 && n >= 3 && depth <= SHARE_DEPTH && self.stop.is_none()).then(|| {
            let nd = Arc::new(Node {
                pos: pos.clone(),
                shadow: self.shadow.clone(),
                reset,
                ff: self.ff,
                path: self.path.clone(),
                depth,
                todo: todo.clone(),
                free: (0..n).map(|_| AtomicBool::new(true)).collect(),
                results: Mutex::new((0..n).map(|_| None).collect()),
                ready: Condvar::new(),
                failed: AtomicBool::new(false),
                closed: AtomicBool::new(false),
                parent: self.task.clone(),
            });
            self.sh.open.lock().unwrap().push(nd.clone());
            nd
        });
        let mut fail_at = |me: &mut Self, pos: &Position, k: usize| {
            *cut = true;
            me.stats.ff_cuts += 1;
            if let Some(key) = k2.filter(|_| me.stop.is_none()) {
                let m = crate::dfpn::canon_move(pos, todo[k] as u16);
                me.sh.bad2.insert(key, m);
            }
        };
        let mut over = false;
        for k in 0..n {
            if let Some(nd) = &node {
                if nd.failed.load(Relaxed) {
                    break;
                }
                if !nd.claim(k) {
                    continue;
                }
            }
            let ch = self.one_reply(pos, todo[k], depth, reset);
            self.hold(ch.bytes.len());
            let bad = !ch.holes.is_empty() && self.ff;
            res[k] = Some(ch);
            if bad {
                fail_at(self, pos, k);
                over = true;
                break;
            }
        }
        if let Some(nd) = &node {
            // the other threads' replies: wait for them, giving this thread's place away meanwhile
            let mut away = false;
            let mut got = nd.results.lock().unwrap();
            while !over {
                let mut missing = false;
                for k in 0..n {
                    if res[k].is_none() {
                        if let Some(ch) = got[k].take() {
                            self.hold(ch.bytes.len());
                            let bad = !ch.holes.is_empty() && self.ff;
                            res[k] = Some(ch);
                            if bad {
                                fail_at(self, pos, k);
                                over = true;
                                break;
                            }
                        } else {
                            missing = true;
                        }
                    }
                }
                if over || !missing {
                    break;
                }
                self.check_limits();
                if self.stop.is_some() {
                    break;
                }
                if !away {
                    away = true;
                    self.sh.leave();
                }
                got = nd.ready.wait_timeout(got, std::time::Duration::from_millis(500)).unwrap().0;
            }
            drop(got);
            nd.closed.store(true, Relaxed);
            self.sh.open.lock().unwrap().retain(|x| !Arc::ptr_eq(x, nd));
            if away {
                self.sh.enter();
            }
        }
        let mut out = Vec::with_capacity(n);
        for (k, ch) in res.into_iter().enumerate() {
            let r = todo[k];
            let ch = ch.unwrap_or_else(|| {
                *truncated = true;
                self.skipped(pos, r, depth + 1)
            });
            out.push((r, ch));
        }
        out
    }

    /// What every other thread does: replies of nodes that are being walked.
    fn help(&mut self) {
        while !self.sh.done.load(Relaxed) {
            self.sh.enter();
            let Some((nd, k)) = self.sh.take() else {
                self.sh.leave();
                std::thread::sleep(std::time::Duration::from_millis(1));
                continue;
            };
            let mut pos = nd.pos.clone();
            self.shadow = nd.shadow.clone();
            self.path = nd.path.clone();
            self.ff = nd.ff;
            self.held = 0;
            self.stop = None;
            self.task = Some(nd.clone());
            let ch = self.one_reply(&mut pos, nd.todo[k], nd.depth, nd.reset);
            self.task = None;
            if nd.ff && !ch.holes.is_empty() {
                nd.failed.store(true, Relaxed);
            }
            nd.results.lock().unwrap()[k] = Some(ch);
            nd.ready.notify_all();
            self.sh.leave();
        }
    }

    fn p2(&mut self, pos: &mut Position, depth: usize) -> Sub {
        self.stats.p2_nodes += 1;
        if wins_now(pos, 2) {
            return self.hole(pos, "P2Wins", depth, 0);
        }
        let empties: Vec<usize> = (0..361u16).map(from_chk).filter(|&c| pos.board[c] == EMPTY).collect();
        if empties.is_empty() {
            return self.hole(pos, "Full", depth, 0);
        }
        let k2 = if self.template_depth == 0 && self.o.fail_memo { Some(crate::dfpn::table_key(pos, 1)) } else { None };
        if let Some(r) = k2.filter(|_| self.ff).and_then(|k| self.sh.bad2.get(k)) {
            let r = crate::dfpn::actual_move(pos, r) as usize;
            assert!(pos.board[r] == EMPTY);
            let su = self.shadow_push(r);
            pos.make(r);
            self.path.push(r);
            let mut ch = self.reply_child(pos, depth + 1);
            self.path.pop();
            pos.undo();
            self.shadow_pop(su);
            if !ch.holes.is_empty() {
                self.stats.ff_cuts += 1;
                ch.bytes = hole_bytes();
                ch.truncated = true;
                return ch;
            }
        }
        let w = win_cells(pos, 1);
        let mut c2v: Vec<u16> = Vec::new();
        pos.capture_moves(2, &mut c2v);
        let captures2 = |r: usize| c2v.iter().any(|&x| x as usize == r);
        let mut holes = Vec::new();
        let mut plays = empties.len() as u64;
        let mut items: Vec<(usize, Vec<u8>)> = Vec::new();
        let mut src = [0u32; 6];
        let mut truncated = false;
        // fail-fast: after the first hole the remaining explicit replies are not walked
        let mut cut = false;
        let held0 = self.held;
        let mut out = Vec::new();
        let mut pass_item: Option<Vec<u8>> = None;
        if !w.is_empty() {
            // the default: prefer a cell whose block still leaves Player 1 an immediate win (an open four)
            let mut d = w[0];
            for &x in &w {
                pos.make(x);
                let more = pos.winner == 0 && !win_cells(pos, 1).is_empty();
                pos.undo();
                if more {
                    d = x;
                    break;
                }
            }
            self.stats.p2d_nodes += 1;
            let todo: Vec<usize> = empties.iter().copied().filter(|&r| r == d || captures2(r)).collect();
            self.stats.defs += (empties.len() - todo.len()) as u64;
            for (r, ch) in self.replies(pos, todo, depth, false, k2, &mut cut, &mut truncated) {
                plays += ch.plays + 1;
                truncated |= ch.truncated;
                for k in 0..6 {
                    src[k] += ch.src[k];
                }
                holes.extend(ch.holes);
                items.push((r, ch.bytes));
            }
            cw::push_p2d(&mut out, to_chk(d));
        } else {
            let t = self.template(pos, depth);
            let mut fits = vec![false; empties.len()];
            if let Some(t) = &t {
                let q0 = to_cpos(pos);
                let fb = crate::fastchk::B::new(&q0);
                for (k, &r) in empties.iter().enumerate() {
                    fits[k] = crate::fastchk::item(&t.bytes, 0, &fb.play(to_chk(r) as usize), self.o.passes) == Some(t.bytes.len());
                    debug_assert_eq!(
                        fits[k],
                        certcheck::check::check_item(self.o.passes, &[], &t.bytes, 0, &certcheck::rules::play(&q0, to_chk(r)), 0) == Ok(t.bytes.len())
                    );
                }
               
            }
            let nfit = fits.iter().filter(|&&f| f).count();
            // rules 2: the template must also refute the pass (it is the line after a pass, so it normally does)
            let pass_fits = !self.o.passes
                || t.as_ref().is_some_and(|t| {
                    let q = certcheck::rules::pass(&to_cpos(pos));
                    certcheck::check::check_item(true, &[], &t.bytes, 0, &q, 0) == Ok(t.bytes.len())
                });
            let use_t = t.is_some() && nfit >= 2 && pass_fits;
            // Player 1 wins after a pass: the explicit replies get the pass position as their shadow (all of them,
            // so it is installed once; every child leaves it as it found it)
            let reset = self.o.shadows && self.template_depth == 0 && (t.is_some() || self.pass_hint(pos));
            let saved = if reset {
                let mut fx = pos.clone();
                flip_side(&mut fx);
                self.stats.shadow_resets += 1;
                Some(std::mem::replace(&mut self.shadow, Some(fx)))
            } else {
                None
            };
            let todo: Vec<usize> = empties.iter().enumerate().filter(|&(k, _)| !(use_t && fits[k])).map(|(_, &r)| r).collect();
            if use_t {
                self.stats.template_instances += nfit as u64;
                self.stats.defs += nfit as u64;
                self.stats.template_misses += todo.len() as u64;
            }
            for (r, ch) in self.replies(pos, todo, depth, reset, k2, &mut cut, &mut truncated) {
                plays += ch.plays + 1;
                truncated |= ch.truncated;
                for k in 0..6 {
                    src[k] += ch.src[k];
                }
                holes.extend(ch.holes);
                items.push((r, ch.bytes));
            }
            if let Some(old) = saved {
                self.shadow = old;
            }
            if use_t {
                let t = t.unwrap();
                plays += nfit as u64 * 8;
                for k in 0..6 {
                    src[k] += t.src[k];
                }
                self.stats.p2t_nodes += 1;
                self.stats.template_used += 1;
                cw::push_p2t(&mut out, &t.bytes);
            } else {
                cw::push_p2(&mut out);
                if self.o.passes {
                    let ch = if cut {
                        truncated = true;
                        None
                    } else {
                        Some(self.pass_child(pos, depth + 1))
                    };
                    if let Some(ch) = ch {
                        plays += ch.plays + 1;
                        truncated |= ch.truncated;
                        for k in 0..6 {
                            src[k] += ch.src[k];
                        }
                        holes.extend(ch.holes);
                        self.hold(ch.bytes.len());
                        pass_item = Some(ch.bytes);
                    } else {
                        pass_item = Some(hole_bytes());
                    }
                }
            }
        }
        let cp = to_cpos(pos);
        let mut k = 0;
        cw::push_slots(&mut out, &cp, |rc| {
            let r = from_chk(rc);
            if k < items.len() && items[k].0 == r {
                k += 1;
                cw::Slot::Item(&items[k - 1].1)
            } else {
                cw::Slot::Def
            }
        });
        if let Some(b) = &pass_item {
            out.extend_from_slice(b);
        }
        // the children's bytes now live in `out`, which the caller holds
        self.held = held0;
        Sub { bytes: out, holes, plays, truncated, src }
    }
}

/// Emits a certificate that Player 1 wins after `root` (engine cells, free rule) to `out`, using `hints` only to
/// propose Player 1 moves. `meta`: the META record's text (JSON; empty: none).
pub fn certify(root: &[usize], hints: &[Hints], o: &EmitOpts, out: &mut (dyn Write + Send), meta: &str) -> Result<EmitReport, String> {
    // an emitter item sits at most one level below `max_depth` (an immediate win after an explicit reply), and the
    // checker refuses nesting beyond MAX_DEPTH (segments restart its count, so its depth is at most the emitter's)
    let oc = EmitOpts { max_depth: o.max_depth.min(MAX_DEPTH as usize - 1), ..o.clone() };
    let o = &oc;
    let mut pos = Position::from_moves(root, false)?;
    if pos.winner != 0 {
        return Err("the root position is already won".into());
    }
    let root_chk: Vec<u16> = root.iter().map(|&c| to_chk(c)).collect();
    let mut w = cw::Writer::with_rules(out, &root_chk, if o.passes { certcheck::check::RULES_PASS } else { certcheck::check::RULES }).map_err(|e| e.to_string())?;
    if !meta.is_empty() {
        w.meta(meta).map_err(|e| e.to_string())?;
    }
    let (compose, inv) = sym_tables();
    let sh = Shared {
        bytes: AtomicU64::new(w.bytes),
        segments: AtomicU64::new(0),
        positions: AtomicU64::new(0),
        w: Mutex::new(w),
        shards: (0..256).map(|_| Mutex::new(Shard::default())).collect(),
        memo_used: AtomicUsize::new(0),
        near: Map64::new(),
        bad: Map64::new(),
        bad2: Map64::new(),
        io_error: Mutex::new(None),
        open: Mutex::new(Vec::new()),
        places: Mutex::new(o.threads.max(1)),
        place: Condvar::new(),
        done: AtomicBool::new(false),
    };
    let t0 = Instant::now();
    let repair = (o.repair_nodes > 0).then(|| {
        let mut t = Table::with_bytes(o.repair_bytes);
        if o.seed_in_place > 0 {
            for h in hints {
                if let Hints::Sorted(v) = h {
                    t.read_in_place(v.clone(), o.seed_in_place > 1);
                }
            }
        }
        for f in &o.repair_seed {
            let t0 = Instant::now();
            match t.load_proofs(f) {
                Ok(n) => eprintln!("certify: repairs know {n} proofs of {f} ({:.1} s)", t0.elapsed().as_secs_f64()),
                Err(e) => eprintln!("certify: {f} not loaded for repairs: {e}"),
            }
        }
        Arc::new(t)
    });
    let ctx = |main: bool| Ctx {
        sh: &sh,
        task: None,
        main,
        o,
        hints,
        vcf: Vcf::with_bits(o.vcf_nodes.max(1), o.vcf_bits.clamp(8, 26)),
        repair: repair.clone(),
        last_move: None,
        repair_df: None,
        repair_leak: 0,
        repair_hints: repair.clone().map(Hints::Table),
        shadow: None,
        path: Vec::new(),
        stats: EmitStats { file_hints: vec![0; hints.len()], ..EmitStats::default() },
        t0,
        last_progress: Instant::now(),
        stop: None,
        template_depth: 0,
        compose,
        inv,
        ff: false,
        held: 0,
    };
    for l in &o.assume {
        let q = Position::from_moves(l, false)?;
        let (form, t) = canon(&q, o.sym);
        let mut p = sh.shard(&form);
        if !p.anchors.contains_key(&form) {
            let a = sh.w.lock().unwrap().assume(&to_cpos(&q)).map_err(|e| e.to_string())?;
            p.anchors.insert(form, (t, a));
        }
    }
    let (sub, mut stats) = std::thread::scope(|sc| {
        // more threads than places: the ones waiting for a result hold no place
        let hs: Vec<_> = (0..if o.threads > 1 { 3 * o.threads } else { 0 })
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(128 << 20)
                    .spawn_scoped(sc, || {
                        let mut c = ctx(false);
                        c.help();
                        std::mem::take(&mut c.stats)
                    })
                    .expect("thread")
            })
            .collect();
        sh.enter();
        let mut c = ctx(true);
        let sub = c.emit(&mut pos, 0);
        sh.done.store(true, Relaxed);
        sh.leave();
        sh.place.notify_all();
        let mut more = EmitStats::default();
        for h in hs {
            more.add(&h.join().expect("a walking thread panicked"));
        }
        // the root's segment last: a helper still finishing a discarded task may write segments until it is joined,
        // and the checker takes the file's last segment as the root (LastNotRoot otherwise)
        let root_pos = to_cpos(&pos);
        c.write_segment(&root_pos, &sub.bytes, &sub.src);
        let mut stats = std::mem::take(&mut c.stats);
        stats.add(&more);
        (sub, stats)
    });
    if let Some(e) = sh.io_error.lock().unwrap().take() {
        return Err(e.to_string());
    }
    stats.seconds = t0.elapsed().as_secs_f64();
    let w = sh.w.into_inner().unwrap();
    let segments = w.segments;
    let bytes_before_end = w.bytes;
    w.end().map_err(|e| e.to_string())?;
    Ok(EmitReport { complete: sub.holes.is_empty() && !sub.truncated, holes: sub.holes, stats, bytes: bytes_before_end + 9, segments })
}

/// A hole as a `.holes` line: reason, the root and path moves (comma-separated, usable as `dfpn-tree --root`),
/// depth, distance of the last move to the nearest other stone, repair MID calls.
pub fn hole_line(root: &[usize], h: &HoleRec) -> String {
    let mv: Vec<String> = root.iter().chain(&h.path).map(|&c| cell_name(c)).collect();
    format!("{}\t{}\t{}\t{}\t{}", h.reason, mv.join(","), h.depth, h.dist, h.repair_mid)
}

/// The counters as JSON. "counters" says what they count: walk effort, except `file_sources` (the moves written
/// in the file) and the report's bytes, segments and holes.
pub fn stats_json(r: &EmitReport) -> String {
    let s = &r.stats;
    let file_src: Vec<String> = SRC_NAMES.iter().zip(s.file_src.iter()).map(|(n, v)| format!("\"{n}\":{v}")).collect();
    format!(
        "{{\"bytes\":{},\"segments\":{},\"complete\":{},\"holes\":{},\"counters\":\"walk effort (discarded candidates and template tries included) except bytes, segments, holes and file_sources; the certificate's composition: certcheck stats\",\"positions\":{},\"p1_nodes\":{},\"p2_nodes\":{},\"p2d_nodes\":{},\"p2t_nodes\":{},\"p1win\":{},\"defs\":{},\"explicit_replies\":{},\"sources\":{{\"win\":{},\"vcf\":{},\"file\":{},\"shadow\":{},\"repair\":{},\"forced\":{}}},\"file_sources\":{{{}}},\"shadow_resets\":{},\"shadow_hints\":{},\"shadow_drops\":{},\"file_hints\":{:?},\"refuted\":{},\"failed_candidates\":{},\"vcf_calls\":{},\"vcf_nodes\":{},\"repair_calls\":{},\"repair_mid\":{},\"repair_proven\":{},\"repair_budget\":{},\"repair_recovered\":{},\"repair_nomove\":{},\"repair_rewalks\":{},\"repair_rewalk_ok\":{},\"ff_cuts\":{},\"ff_rewalks\":{},\"held_peak\":{},\"share_hits\":{},\"share_hits_sym\":{},\"memo_promotions\":{},\"anchors\":{},\"template_tries\":{},\"template_used\":{},\"template_instances\":{},\"template_misses\":{},\"hole_events\":{},\"near_skips\":{},\"bad_skips\":{},\"compact_dropped\":{},\"compact_saved\":{},\"seconds\":{:.3}}}",
        r.bytes,
        r.segments,
        r.complete,
        r.holes.len(),
        s.positions,
        s.p1_nodes,
        s.p2_nodes,
        s.p2d_nodes,
        s.p2t_nodes,
        s.p1win,
        s.defs,
        s.explicit_replies,
        s.src_win,
        s.src_vcf,
        s.src_file,
        s.src_shadow,
        s.src_repair,
        s.src_forced,
        file_src.join(","),
        s.shadow_resets,
        s.shadow_hints,
        s.shadow_drops,
        s.file_hints,
        s.refuted,
        s.failed_candidates,
        s.vcf_calls,
        s.vcf_nodes,
        s.repair_calls,
        s.repair_mid,
        s.repair_proven,
        s.repair_budget,
        s.repair_recovered,
        s.repair_nomove,
        s.repair_rewalks,
        s.repair_rewalk_ok,
        s.ff_cuts,
        s.ff_rewalks,
        s.held_peak,
        s.share_hits,
        s.share_hits_sym,
        s.memo_promotions,
        s.anchors,
        s.template_tries,
        s.template_used,
        s.template_instances,
        s.template_misses,
        s.hole_events,
        s.near_skips,
        s.bad_skips,
        s.compact_dropped,
        s.compact_saved,
        s.seconds
    )
}

// ---------------------------------------------------------------------------------------------------------------
// Inputs: proofs files through the hygiene gate.

/// What one proofs file is (from its header) and what the gate decided.
#[derive(Clone, Debug)]
pub struct InputNote {
    pub path: String,
    pub bytes: u64,
    pub format: u8,
    pub tag: Option<u16>,
    pub flags: u8,
    pub note: String,
    /// the gate's decision (`hygiene::Admit`): the assumption and taint bits the file brings (0: strict, including
    /// an untagged file the reviewed whitelist established), admitted only by `--allow-nonstrict-inputs`, whitelisted
    pub admit_bits: u16,
    pub allowed: bool,
    pub whitelisted: bool,
}

impl InputNote {
    /// Whether these hints are not strict by the gate's decision (META `hints_nonstrict`).
    pub fn nonstrict(&self) -> bool {
        self.admit_bits != 0 || self.allowed
    }
}

/// Reads each proofs file's header and admits it: format 3 or 2, not the tournament rule, known tag bits, no
/// uncertified-mode flags (unless `uncertified`), and the hygiene gate (`check_input`; with no gate installed,
/// as in tests, anything but a strict tag is refused unless `allow`). Then loads them as sorted hints.
pub fn load_hints(paths: &[String], allow: bool, uncertified: bool, moveless: bool) -> Result<(Vec<Hints>, Vec<InputNote>), String> {
    use std::io::Read;
    let mut notes = Vec::new();
    for p in paths {
        let len = std::fs::metadata(p).map_err(|e| format!("{p}: {e}"))?.len();
        let mut f = std::fs::File::open(p).map_err(|e| format!("{p}: {e}"))?;
        let mut head = [0u8; 16];
        let n = f.read(&mut head).map_err(|e| format!("{p}: {e}"))?;
        let (format, tag, flags, rules) = if n >= 16 && &head[..8] == b"PNPROOF\x03" {
            let t = u16::from_le_bytes([head[14], head[15]]);
            (3u8, if t == 0 { None } else { Some(t) }, head[12], head[13])
        } else if n >= 8 && &head[..8] == b"PNPROOF\x02" {
            (2u8, None, 0u8, 0u8)
        } else {
            return Err(format!("{p} is not a format 2 or 3 proofs file"));
        };
        if rules == crate::dfpn::RULES_TOURNAMENT {
            return Err(format!("{p} holds proofs of the tournament rule; certificates use the free opening"));
        }
        if let Some(t) = tag {
            if !crate::hygiene::tag_known(t) {
                return Err(format!("{p} has mode tag {t:#06x} with bits this build does not know"));
            }
        }
        if flags & crate::dfpn::PROOFS_UNCERTIFIED != 0 && !uncertified {
            return Err(format!("{p} holds proofs of uncertified modes ({}): add --load-proofs-uncertified to take them as hints", crate::dfpn::uncertified_names(flags)));
        }
        let gate = crate::hygiene::gate();
        let admit = crate::hygiene::check_input(gate, crate::hygiene::run_mode(), "proofs file", true, tag, &mut || crate::sha256::file(p)).map_err(|e| format!("{p} {e}"))?;
        if gate.is_none() && tag.is_none_or(|t| t & crate::hygiene::ASSUMED != 0) && !allow {
            return Err(format!("{p} is not strict-tagged (mode {}): certify takes strict proofs only (allow: --allow-nonstrict-inputs)", crate::hygiene::mode_text(tag)));
        }
        let note = crate::hygiene::admit_text(tag, &admit);
        notes.push(InputNote { path: p.clone(), bytes: len, format, tag, flags, note, admit_bits: admit.bits, allowed: admit.allowed, whitelisted: admit.whitelisted });
    }
    if paths.is_empty() {
        return Ok((Vec::new(), notes));
    }
    let mut hints = Vec::new();
    for p in paths {
        let (h, _) = Hints::load_with(&[p.as_str()], false, moveless).map_err(|e| format!("{p}: {e}"))?;
        hints.push(h);
    }
    Ok((hints, notes))
}
