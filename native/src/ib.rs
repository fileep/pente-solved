//! Infinite-board exploration mode (lab idea B1, docs/lab/PLAN.md), on the 19x19 engine. Off by default; results
//! that use it are EXPLORATION results, not proofs (docs/lab/ASSUMPTIONS.md).
//!
//! * `--near D` (assumption A1): at every defender node, in df-pn jobs (`Dfpn::gen_moves`) and in the tree's reply
//!   stage (`ptree::sym_replies`), a reply farther than D (Chebyshev) from every stone is not searched: it counts
//!   as lost for the defender. 0 (the default) is off.
//! * `--lattice-sym` (assumptions A2, A3): table keys are canonical over every lattice isometry (the 8 orientations,
//!   each translated so its stones' bounding box starts at the origin), with capture counts and side to move; a
//!   stored best move is kept in that canonical frame (bounding box centred on K10). Moves at a node (defender
//!   replies, and the attacker's candidates) are merged under the position's full lattice stabilizer, so a
//!   position symmetric about any line or point of the lattice (not only about K10) has each class searched once.
//! * `--lattice-merge-only`: with `--lattice-sym`, merges moves under the lattice stabilizer but keeps the board's
//!   table keys (within one search, translated transpositions are rare: the census found none on the quick suite,
//!   so the canonical keys may cost more than they share).
//! * `--lattice-census`: also counts how many distinct positions (board-canonical keys) the table writes fall into
//!   per lattice class (memory: two hash sets; for measurements only).
//!
//! Tuning flags (lab/b1-tune, docs/lab/PLAN.md row B1; all off by default, each needs `--near` or `--lattice-sym`):
//!
//! * `--near-quiet`: `--near` acts only at quiet (full-width) defender nodes and never drops a capture: forced
//!   nodes (a four or a capture win to answer) and zone nodes (the attacker wins by continuous fours after a pass:
//!   the list is that win's cells and the defender's counters) keep every reply. A1 where its far-move argument
//!   applies.
//! * `--near-last K` (assumption A1b): the distance is measured to the cells of the last K moves (both sides)
//!   instead of every stone; defender captures are always kept. Much smaller quiet lists once the board fills.
//! * `--near-seed`: the pass stage's give-up rule (df-pn, and the tree's reply stage) counts the replies `--near`
//!   dropped at the node as replayed and proven, up to half the rule's minimum, as proof transfers already do. Without
//!   the far replies (replayed first, and mostly proven) a node gives up on its near replies after the first few
//!   failures, which the board run never does.
//! * `--near-seed-full`: as `--near-seed`, but the seed is the number of replies `--near` dropped at the node (all
//!   counted as replayed and proven), so the rule sees what the board run sees after its far replies: a quiet node
//!   then replays every near reply, as on the board, instead of giving up after a few failures.
//! * `--lattice-plies P`: lattice merging (`--lattice-sym`) only at df-pn nodes within P plies of the job's root
//!   (the tree's reply stage always): the stabilizer is computed at every new node otherwise, and the screen found a
//!   lattice symmetry the board lacks only at roots.
//! * `--lattice-rep-centre`: a merged class of moves is represented by its member nearest the board's centre
//!   (ties: the lowest cell) instead of its lowest cell (the tree) or its first in list order (df-pn): the class is
//!   one position on the infinite board (A2), but the 19x19 engine still meets the edge, and the lowest cell is the
//!   member nearest the lower-left edge.
//! * `--ib-profile`: one line per worker at the end of the run (defender nodes by kind and what `--near` dropped
//!   there, pass stages and their replays with time, move-list and set-up time, stabilizer calls).
//! * `--near-p1 D` (A1c, "both players near"; lab/fast1): at attacker (Player 1) nodes, in df-pn jobs
//!   (`Dfpn::gen_moves`, so also the tree's OR candidates, which come from that generator) and where the tree's
//!   portfolio puts a book move or a twin's move among them, only Player 1's moves within D (Chebyshev) of a stone
//!   are kept, plus its captures and its winning move. Not at all while Player 2 has a four or a capture-win threat
//!   (every answer must stay). Restricting the attacker is sound (it can only miss wins), so A1c adds no
//!   assumption. Needs no `--near`. Note: df-pn's quiet attacker candidates already come from cells within 2 of a
//!   stone (`pos.near[1]`), at most the attacker width of them, so D >= 2 drops only must-defend zone cells,
//!   win-history extras and kept tactical moves that lie farther out.
//!
//! In order.rs (the tree's OR ordering), off by default: `--or-forcing-calls N`, `--or-forcing-four` and
//! `--or-probe-clean K` (see there).
//!
//! What the screen showed (lab/b1-tune, 1 December 2026; single-threaded MID counts):
//! * `--lattice-sym` gains only where a root is symmetric about a line the board lacks (column J: j10-J12, J7, J9),
//!   by merging P2's two critical defences (G10, L10) at the root, so the root's first df-pn job (200,000 MID calls)
//!   proves it (J12: 2.01M -> 179,730, one job instead of 11) instead of failing and growing the tree. Lattice keys
//!   add nothing there (`--lattice-merge-only` gives the same counts) and perturb the tree elsewhere (N8 +35%).
//! * Replay steps count as MID calls (`simulate`): on the board 60% of a run's MID calls are cheap pass-stage
//!   replays of far replies. `--near` removes them, so a job of the same MID budget does about twice the real work:
//!   more first jobs succeed and the trees shrink (K14 8 -> 3 nodes), at a lower MID rate per CPU-second. The same
//!   effect without A1: `--job-nodes 400000`.
//! * `--near` loses j10-N8 through the OR ordering, not through a missing far reply: L10's 200,000-call job fails,
//!   and the portfolio classes the winning K11 "forcing" (its pass proof in the table records a last-frame work of 2
//!   calls, 23 on the board), which takes it out of the quiet-ok list (9th instead of 2nd). Larger jobs
//!   (`--job-nodes 400000`) prove L10 in its own job and avoid the ordering altogether. Re-classing the probes
//!   (`--or-forcing-four`, `--or-forcing-calls 1`, `--or-probe-clean 2`) fixes N8 but costs N10, which needs H12
//!   among the first five candidates at its own L10.
//! * Screen totals (8 positions, MID calls, all solved): no flags 8.81M; `--lattice-sym --lattice-merge-only
//!   --near 3` 5.73M; the same with `--job-nodes 400000` 4.28M, with `--near-quiet` too 4.10M, with `--near-last 6`
//!   instead 3.65M; `--lattice-sym --lattice-merge-only --job-nodes 400000` (no A1) 5.86M.
//!
//! The options are read once from the command line, like `andx`. Counters are process-wide (`report`).
use crate::board::*;
use std::collections::HashSet;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IbOpts {
    /// defender replies farther than this from every stone are skipped (0: off)
    pub near: i32,
    pub lattice: bool,
    /// lattice merging only: board-canonical table keys
    pub merge_only: bool,
    pub census: bool,
    /// `--near-quiet`: `--near` at quiet defender nodes only, captures kept
    pub near_quiet: bool,
    /// `--near-last K`: distance to the last K moves' cells (0: to every stone)
    pub near_last: usize,
    /// `--near-seed`: the replies `--near` dropped count as proven replays in the pass stages' give-up rule
    pub near_seed: bool,
    /// `--near-seed-full`: the seed is the number of replies `--near` dropped
    pub near_seed_full: bool,
    /// `--lattice-plies P`: lattice merging only within P plies of a df-pn job's root (-1: everywhere)
    pub lattice_plies: i32,
    /// `--lattice-rep-centre`: a merged class keeps its member nearest the centre
    pub rep_centre: bool,
    /// `--ib-profile`: per-worker profile line
    pub profile: bool,
    /// `--keep-counters`: the reply filters (`--near`, `--near-last`, `--box`) always keep the defender's counter-threats
    /// (its fours, captures and capture threats, `threat::global_counters`), not only its captures
    pub keep_counters: bool,
    /// `--box W` (A9): both players' quiet moves stay inside the W x W square around the centre (Player 1 at every
    /// node, Player 2 at quiet nodes; Player 2's captures are always kept); 0: off
    pub box_w: i32,
    /// `--near-p1 D` (A1c): Player 1's moves farther than D from every stone are dropped at attacker nodes where
    /// Player 2 has no four and no capture-win threat (captures and the winning move kept); 0: off
    pub near_p1: i32,
    /// `--box-p2`: the box restricts Player 2's quiet replies only (Player 1 stays free)
    pub box_p2: bool,
}

impl Default for IbOpts {
    fn default() -> IbOpts {
        IbOpts {
            near: 0,
            lattice: false,
            merge_only: false,
            census: false,
            near_quiet: false,
            near_last: 0,
            near_seed: false,
            near_seed_full: false,
            lattice_plies: -1,
            rep_centre: false,
            profile: false,
            keep_counters: false,
            box_w: 0,
            near_p1: 0,
            box_p2: false,
        }
    }
}

impl IbOpts {
    pub fn active(&self) -> bool {
        self.near > 0 || self.lattice || self.box_w > 0 || self.near_p1 > 0
    }
    pub fn from_args(args: &[String]) -> IbOpts {
        let val = |f: &str| args.iter().position(|a| a == f).and_then(|i| args.get(i + 1)).and_then(|v| v.parse::<i64>().ok());
        let has = |f: &str| args.iter().any(|a| a == f);
        IbOpts {
            near: val("--near").unwrap_or(0) as i32,
            lattice: has("--lattice-sym"),
            merge_only: has("--lattice-merge-only"),
            census: has("--lattice-census"),
            near_quiet: has("--near-quiet"),
            near_last: val("--near-last").unwrap_or(0).max(0) as usize,
            near_seed: has("--near-seed"),
            near_seed_full: has("--near-seed-full"),
            lattice_plies: val("--lattice-plies").unwrap_or(-1) as i32,
            rep_centre: has("--lattice-rep-centre"),
            profile: has("--ib-profile"),
            keep_counters: has("--keep-counters"),
            box_w: val("--box").unwrap_or(0).clamp(0, 19) as i32,
            near_p1: val("--near-p1").unwrap_or(0).clamp(0, 19) as i32,
            box_p2: has("--box-p2"),
        }
    }
}

static OPTS: OnceLock<IbOpts> = OnceLock::new();

#[inline]
pub fn get() -> IbOpts {
    *OPTS.get_or_init(|| IbOpts::from_args(&std::env::args().collect::<Vec<_>>()))
}
/// Whether table keys (and stored best moves) are lattice-canonical.
#[inline]
pub fn lattice() -> bool {
    let o = get();
    o.lattice && !o.merge_only
}
/// Tests: sets the options (once per process; false if they were already set or read).
pub fn set_for_test(o: IbOpts) -> bool {
    OPTS.set(o).is_ok()
}

thread_local! {
    /// a board-mode stretch on this thread (`--or-probe-clean 2`: the portfolio's probes run without `--near`)
    static BOARD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
/// The `--near` distance in force on this thread: the option, or 0 inside a board-mode stretch (`set_board`).
#[inline]
pub fn near_d() -> i32 {
    let d = get().near;
    if d > 0 && BOARD.with(|b| b.get()) { 0 } else { d }
}
/// The `--near-p1` distance in force on this thread (0 inside a board-mode stretch, as `near_d`).
#[inline]
pub fn near_p1_d() -> i32 {
    let d = get().near_p1;
    if d > 0 && BOARD.with(|b| b.get()) { 0 } else { d }
}
/// Starts (true) or ends a board-mode stretch on this thread; returns the previous state.
pub fn set_board(on: bool) -> bool {
    BOARD.with(|b| b.replace(on))
}

/// The move-cache salt of the options in force on this thread (hygiene, docs/lab/assumptions-proof-plan.md
/// section 5): XORed into `Dfpn`'s move-cache keys (and so into `--par-moves`' shared ones), so a process that
/// mixed filtered (infinite-board) and board move lists could never hand one for the other. 0 when no option
/// filters or merges moves on this thread (a strict run, or a board-mode stretch without `--lattice-sym` or
/// `--box`), so strict runs keep their keys bit for bit. Otherwise a hash of every option that shapes a list, odd
/// and below 2^58: XOR with a constant is a bijection, and `key >> 58` (the shared cache's shard) is unchanged, so
/// the caches hold and drop the same lists as without it (they are probed and cleared by count, never iterated).
pub fn mc_salt() -> u64 {
    let o = get();
    let (nd, p1) = (near_d().max(0), near_p1_d().max(0));
    if nd == 0 && p1 == 0 && !o.lattice && o.box_w <= 0 {
        return 0;
    }
    let mut h = 0x6d63_5f69_625f_7361u64;
    for v in [nd as u64, o.near_quiet as u64, o.near_last as u64, o.keep_counters as u64, o.lattice as u64, o.merge_only as u64, o.lattice_plies as i64 as u64, o.rep_centre as u64, o.box_w.max(0) as u64, o.box_p2 as u64, p1 as u64] {
        h = (h ^ v).wrapping_add(0x9e37_79b9_7f4a_7c15);
        h = (h ^ (h >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h = (h ^ (h >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        h ^= h >> 31;
    }
    (h | 1) & ((1u64 << 58) - 1)
}

/// df-pn defender nodes and replies skipped by `--near`; nodes whose lattice stabilizer is larger than the board's
/// and the moves merged there; the same for the tree's reply stage
pub static NEAR_NODES: AtomicU64 = AtomicU64::new(0);
pub static NEAR_SKIPPED: AtomicU64 = AtomicU64::new(0);
pub static NEAR_KEPT: AtomicU64 = AtomicU64::new(0);
pub static LAT_NODES: AtomicU64 = AtomicU64::new(0);
pub static LAT_MERGED: AtomicU64 = AtomicU64::new(0);
pub static TREE_NEAR_SKIPPED: AtomicU64 = AtomicU64::new(0);
pub static TREE_LAT_NODES: AtomicU64 = AtomicU64::new(0);
pub static TREE_LAT_MERGED: AtomicU64 = AtomicU64::new(0);
pub static TREE_REPLIES: AtomicU64 = AtomicU64::new(0);
/// `--near-p1`: attacker lists with moves dropped, the moves dropped, and attacker lists left whole because Player 2
/// had a four or a capture-win threat
pub static P1_NODES: AtomicU64 = AtomicU64::new(0);
pub static P1_SKIPPED: AtomicU64 = AtomicU64::new(0);
pub static P1_FORCED: AtomicU64 = AtomicU64::new(0);
static CENSUS: Mutex<Option<(HashSet<u64>, HashSet<(u64, u64)>)>> = Mutex::new(None);

/// `--box W`: whether cell c lies in the W x W square around the centre (columns and rows c0..c0+W-1 with
/// c0 = 9 - (W-1)/2, so an even W reaches one further right and up).
/// Cells are padded-board indices (`board::idx`, W = 25 with a 3-cell margin): the first version read them as
/// 19-wide (`c % 19`, `c / 19`) and its "box" was a scattered band of cells in rows 13-18 that held neither K10
/// nor its neighbours (box-check.md), so every box result before this fix measured something else.
#[inline]
pub fn in_box(c: usize, w: i32) -> bool {
    let lo = 9 - (w - 1) / 2;
    let (x, y) = (crate::board::col_of(c), crate::board::row_of(c));
    x >= lo && x < lo + w && y >= lo && y < lo + w
}

/// The defender's moves every reply filter keeps: its captures, plus (`--keep-counters`) its fours and capture threats.
pub fn kept_replies(pos: &Position, out: &mut Vec<u16>) {
    if get().keep_counters {
        crate::threat::global_counters(pos, pos.to_move, out);
    } else {
        pos.capture_moves(pos.to_move, out);
    }
}

#[cfg(test)]
mod box_tests {
    use super::in_box;
    use crate::board::*;

    /// The box is the W x W square around K10: K10 and its ring in, the cells just outside out.
    #[test]
    fn box_is_the_square_around_the_centre() {
        let c = |s: &str| parse_cell(s).unwrap();
        assert!(in_box(CENTER, 1) && in_box(CENTER, 7));
        for s in ["G7", "N7", "G13", "N13", "K10", "J11", "H10"] {
            assert!(in_box(c(s), 7), "{s} is in box 7");
        }
        for s in ["F10", "O10", "K6", "K14", "S18", "N17", "A15"] {
            assert!(!in_box(c(s), 7), "{s} is not in box 7");
        }
        let n = (0..SIZE).filter(|&i| col_of(i) >= 0 && col_of(i) < 19 && row_of(i) >= 0 && row_of(i) < 19 && in_box(i, 9)).count();
        assert_eq!(n, 81);
    }
}

/// Whether c is within Chebyshev distance d of a stone.
#[inline]
pub fn is_near(pos: &Position, c: usize, d: i32) -> bool {
    if (1..=3).contains(&d) {
        return pos.near[d as usize - 1][c] > 0;
    }
    pos.stones[..pos.n_stones].iter().any(|&s| cheb(s as usize, c) <= d)
}

/// The cells within Chebyshev distance d of a stone (`near_last` 0) or of one of the last `near_last` moves' cells,
/// as a mask: one pass over the stones instead of one per reply (`--near` above 3 tested each reply against every
/// stone). `None` when `is_near` is a table read already (d 1..3, every stone).
pub fn near_mask(pos: &Position, d: i32, near_last: usize) -> Option<[bool; SIZE]> {
    if near_last == 0 && (1..=3).contains(&d) {
        return None;
    }
    let mut m = [false; SIZE];
    let mut mark = |s: usize| {
        if s >= SIZE {
            return;
        }
        let (x, y) = (col_of(s), row_of(s));
        for v in (y - d).max(0)..=(y + d).min(N as i32 - 1) {
            for u in (x - d).max(0)..=(x + d).min(N as i32 - 1) {
                m[idx(u as usize, v as usize)] = true;
            }
        }
    };
    if near_last > 0 {
        let k = near_last.min(pos.move_count);
        for i in 0..k {
            mark(pos.hist[pos.move_count - 1 - i] as usize);
        }
    } else {
        for &s in &pos.stones[..pos.n_stones] {
            mark(s as usize);
        }
    }
    Some(m)
}

/// `--near-p1` at an attacker node (Player 1 to move): the distance and the cells always kept.
pub struct NearP1 {
    d: i32,
    mask: Option<[bool; SIZE]>,
    keep: Vec<u16>,
}

impl NearP1 {
    /// The filter for `pos` (Player 1 to move), or None when Player 1's moves stay as listed: the flag is off (or a
    /// board-mode stretch runs), or Player 2 has a four or a capture-win threat (Player 1's answers, a five's cell
    /// or a capture anywhere, must all stay; df-pn counts these in `P1_FORCED`). Checked on the position itself,
    /// whatever the search's capture-threat options.
    pub fn at(pos: &Position) -> Option<NearP1> {
        let d = near_p1_d();
        if d <= 0 {
            return None;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if pos.n4(opp) > 0 || (pos.captures[opp as usize] >= 4 && pos.find_capture(opp).is_some()) {
            return None;
        }
        // kept however far: Player 1's captures and its winning move (a five's cell, or the fifth capture)
        let mut keep = Vec::new();
        pos.capture_moves(me, &mut keep);
        if let Some(w) = pos.winning_move(me) {
            keep.push(w as u16);
        }
        Some(NearP1 { d, mask: near_mask(pos, d, 0), keep })
    }
    /// Whether Player 1 may play c.
    #[inline]
    pub fn ok(&self, pos: &Position, c: usize) -> bool {
        let near = match &self.mask {
            Some(m) => m[c],
            None => is_near(pos, c, self.d),
        };
        near || self.keep.contains(&(c as u16))
    }
    /// Counts one list's dropped moves (`P1_NODES`, `P1_SKIPPED`).
    pub fn count(skipped: usize) {
        if skipped > 0 {
            P1_NODES.fetch_add(1, Relaxed);
            P1_SKIPPED.fetch_add(skipped as u64, Relaxed);
        }
    }
    /// Drops the moves Player 1 may not play from a list of cells (counted).
    pub fn retain(&self, pos: &Position, moves: &mut Vec<u16>) {
        let n0 = moves.len();
        moves.retain(|&m| self.ok(pos, m as usize));
        Self::count(n0 - moves.len());
    }
}

/// A position's lattice-canonical form: its key, and the frame its canonical best moves live in (cell c maps to
/// `sym[s][c]` shifted by (ou, ov)).
#[derive(Clone, Copy, Debug)]
pub struct Canon {
    pub key: u64,
    pub s: usize,
    pub ou: i32,
    pub ov: i32,
}

/// Per orientation: the hash of the stones translated so their bounding box starts at the origin, and that box
/// (min column, min row, width, height) in the orientation's frame.
fn oriented(pos: &Position) -> ([u64; 8], [(i32, i32, i32, i32); 8]) {
    let t = tables();
    let (mut x0, mut y0, mut x1, mut y1) = (i32::MAX, i32::MAX, i32::MIN, i32::MIN);
    for &c in &pos.stones[..pos.n_stones] {
        let (x, y) = (col_of(c as usize), row_of(c as usize));
        x0 = x0.min(x);
        y0 = y0.min(y);
        x1 = x1.max(x);
        y1 = y1.max(y);
    }
    let mut h = [0u64; 8];
    let mut bb = [(0, 0, 0, 0); 8];
    let (a, b) = (idx(x0 as usize, y0 as usize), idx(x1 as usize, y1 as usize));
    for s in 0..8 {
        let (ca, cb) = (t.sym[s][a] as usize, t.sym[s][b] as usize);
        let (mu, mv) = (col_of(ca).min(col_of(cb)), row_of(ca).min(row_of(cb)));
        bb[s] = (mu, mv, (col_of(ca) - col_of(cb)).abs() + 1, (row_of(ca) - row_of(cb)).abs() + 1);
        // idx is linear: sym[s][c] - off is the cell of (u - mu, v - mv)
        let off = mv as usize * W + mu as usize;
        let mut k = 0u64;
        for &c in &pos.stones[..pos.n_stones] {
            let c = c as usize;
            k ^= t.z[pos.board[c] as usize * SIZE + t.sym[s][c] as usize - off];
        }
        h[s] = k;
    }
    (h, bb)
}

fn extras(pos: &Position) -> u64 {
    let t = tables();
    t.zcap[8 + (pos.captures[1] as usize).min(7)] ^ t.zcap[16 + (pos.captures[2] as usize).min(7)] ^ if pos.to_move == 2 { t.zside } else { 0 }
}

pub fn canon(pos: &Position) -> Canon {
    if pos.n_stones == 0 {
        return Canon { key: extras(pos) ^ 0x5bd1_e995_1234_5678, s: 0, ou: 0, ov: 0 };
    }
    let (h, bb) = oriented(pos);
    let mut s = 0;
    for k in 1..8 {
        if h[k] < h[s] {
            s = k;
        }
    }
    let (mu, mv, w, ht) = bb[s];
    let (cu, cv) = (MID as i32 - (w - 1) / 2, MID as i32 - (ht - 1) / 2);
    Canon { key: h[s] ^ extras(pos), s, ou: cu - mu, ov: cv - mv }
}

#[inline]
fn on(u: i32, v: i32) -> Option<usize> {
    ((0..N as i32).contains(&u) && (0..N as i32).contains(&v)).then(|| idx(u as usize, v as usize))
}

/// A move in the canonical frame (`NOMOVE` when it falls off the board there).
pub fn to_canon(pos: &Position, m: u16, nomove: u16) -> u16 {
    let c = canon(pos);
    let d = tables().sym[c.s][m as usize] as usize;
    on(col_of(d) + c.ou, row_of(d) + c.ov).map_or(nomove, |x| x as u16)
}
/// The inverse of `to_canon`.
pub fn from_canon(pos: &Position, m: u16, nomove: u16) -> u16 {
    let c = canon(pos);
    let t = tables();
    on(col_of(m as usize) - c.ou, row_of(m as usize) - c.ov).map_or(nomove, |d| t.sym[t.sym_inv[c.s]][d])
}

/// The position's lattice stabilizer: (s, du, dv) maps cell c to `sym[s][c]` shifted by (du, dv). Always holds
/// the identity first.
pub fn stabilizer(pos: &Position) -> Vec<(usize, i32, i32)> {
    if pos.n_stones == 0 {
        return pos.stabilizer().into_iter().map(|s| (s, 0, 0)).collect();
    }
    let (h, bb) = oriented(pos);
    (0..8).filter(|&s| h[s] == h[0]).map(|s| (s, bb[0].0 - bb[s].0, bb[0].1 - bb[s].1)).collect()
}

/// The image of cell c under a stabilizer element, if it is on the board.
#[inline]
pub fn image(g: (usize, i32, i32), c: usize) -> Option<usize> {
    let d = tables().sym[g.0][c] as usize;
    on(col_of(d) + g.1, row_of(d) + g.2)
}

/// The class representative of c: the lowest on-board image.
pub fn rep(stab: &[(usize, i32, i32)], c: usize) -> usize {
    stab.iter().filter_map(|&g| image(g, c)).min().unwrap_or(c)
}

/// The on-board image of c nearest the board's centre (squared distance; ties: the lowest cell).
pub fn rep_centre(stab: &[(usize, i32, i32)], c: usize) -> usize {
    let d2 = |x: usize| {
        let (u, v) = (col_of(x) - MID as i32, row_of(x) - MID as i32);
        u * u + v * v
    };
    stab.iter().filter_map(|&g| image(g, c)).min_by_key(|&x| (d2(x), x)).unwrap_or(c)
}

/// The class representative under the options in force (`--lattice-rep-centre`: `rep_centre`, else `rep`).
#[inline]
pub fn class_rep(stab: &[(usize, i32, i32)], c: usize) -> usize {
    if get().rep_centre { rep_centre(stab, c) } else { rep(stab, c) }
}

/// `--lattice-census`: records one table write.
pub fn census(pos: &Position, lattice_key: u64) {
    let mut g = CENSUS.lock().unwrap();
    let (l, p) = g.get_or_insert_with(|| (HashSet::new(), HashSet::new()));
    l.insert(lattice_key);
    p.insert((lattice_key, pos.canon_key()));
}

/// The tuning flags in force (empty when none).
fn tune_text(o: &IbOpts) -> String {
    let mut v: Vec<String> = Vec::new();
    if o.near_quiet {
        v.push("near-quiet".into());
    }
    if o.near_last > 0 {
        v.push(format!("near-last {}", o.near_last));
    }
    if o.near_seed {
        v.push("near-seed".into());
    }
    if o.near_seed_full {
        v.push("near-seed-full".into());
    }
    if o.lattice_plies >= 0 {
        v.push(format!("lattice-plies {}", o.lattice_plies));
    }
    if o.keep_counters {
        v.push("keep-counters".into());
    }
    if o.rep_centre {
        v.push("lattice-rep-centre".into());
    }
    if o.box_w > 0 {
        v.push(format!("box {}{} (A9)", o.box_w, if o.box_p2 { " p2-only" } else { "" }));
    }
    if o.near_p1 > 0 {
        v.push(format!("near-p1 {} (A1c)", o.near_p1));
    }
    if v.is_empty() { String::new() } else { format!(" [{}]", v.join(", ")) }
}

/// The run's tag and counters (one line), when the mode is on.
pub fn report() -> Option<String> {
    let o = get();
    if !o.active() {
        return None;
    }
    let ld = |a: &AtomicU64| a.load(Relaxed);
    let mut s = format!(
        "EXPLORATION (infinite-board mode B1; assumes{}{}{}): near {} lattice-sym {} (lattice keys {}){}; df-pn: {} defender nodes with replies skipped, {} replies skipped, {} kept; {} nodes with a lattice symmetry the board lacks, {} moves merged there; tree reply stage: {} replies listed, {} skipped as far, {} AND nodes with a new lattice symmetry, {} replies merged",
        if o.near > 0 { " A1" } else { "" },
        if o.near > 0 && o.near_last > 0 { " A1b" } else { "" },
        if o.lattice { " A2 A3" } else { "" },
        o.near,
        o.lattice,
        lattice(),
        tune_text(&o),
        ld(&NEAR_NODES),
        ld(&NEAR_SKIPPED),
        ld(&NEAR_KEPT),
        ld(&LAT_NODES),
        ld(&LAT_MERGED),
        ld(&TREE_REPLIES),
        ld(&TREE_NEAR_SKIPPED),
        ld(&TREE_LAT_NODES),
        ld(&TREE_LAT_MERGED)
    );
    if o.near_p1 > 0 {
        s += &format!(
            "; near-p1 {} (A1c, sound): {} attacker lists with moves skipped, {} moves skipped, {} lists left whole (Player 2 four or capture-win threat)",
            o.near_p1,
            ld(&P1_NODES),
            ld(&P1_SKIPPED),
            ld(&P1_FORCED)
        );
    }
    if let Some((l, p)) = CENSUS.lock().unwrap().as_ref() {
        s += &format!("; census: {} table-written positions (board-canonical) in {} lattice classes ({} merged)", p.len(), l.len(), p.len() - l.len());
    }
    Some(s)
}
