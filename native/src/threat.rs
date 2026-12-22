//! Threat solvers.
//!
//! * `vcf`: victory by continuous fours. Sound: the attacker only makes five-threats and the defender is given
//!   every block, every capture and any immediate win, so a returned line is a proof. With `capture_threats`
//!   (the default) a threat to win by the fifth capture counts like a four: the attacker's forcing moves are
//!   then any move after which it could win at once, and the defender also gets every capture cell of the
//!   attacker (blocking it). `tests/capture_threats.rs` checks such wins against full-width defence. With
//!   `capture_opens` (off by default: about 3.4 times the CPU per df-pn step) captures that open a four count
//!   at any capture count, not only from three captures.
//! * `vct`: victory by continuous threats (fours and threes) with relevance zones. At each defender node the
//!   defender first "passes"; the attacker must then win by VCF (else the threat is not a threat). The defender is
//!   then given every move in the zone that VCF proof depended on, plus every global counter (own four, capture,
//!   capture threat). This is the threat-space idea of Allis' gomoku proof, extended for captures. It is checked
//!   against full-width defence in the tests; treat its wins as strong evidence, and VCF wins as proofs.
//! * The VCF zone (`Vcf::solve_zone`) is what the provers rely on at quiet defender nodes: a defender stone
//!   outside zone and `global_counters` must leave the VCF proof tree working unchanged. Besides the moves and
//!   five-windows of the line it holds every cell where such a stone could add a defender option inside the tree:
//!   the flanks of attacker pairs at every defender node (pairs the line forms or exposes, not only those on the
//!   board at the start), cells where an attacker four would capture it with another defender stone, and the
//!   cells that would complete a defender four after a defender reply (including lines a capture clears).
//!   `tests/zone_capture.rs` brute-forces this claim. Capture threats need nothing more: every winning cell of
//!   the attacker at a defender node (five cells, and with four captures its capture cells) is one of the
//!   defender's answers there, and every answer is in the zone, so a defender stone outside it blocks none of
//!   them; the pair under threat is the defender's own and can only be taken by the attacker.
//!
//! Saved proofs: a change here that could make an earlier proof wrong (a zone, a defender move set, a terminal
//! test, what VCF or VCT accept) must bump `dfpn::PROOF_EPOCH`, so proofs files saved before it are refused.

use crate::board::*;
use crate::eval::{move_score, move_score_line};
#[cfg(feature = "fusedkey")]
use crate::bitboard::key_cell;
/// Lossy direct-mapped set of 64-bit keys (failed searches by position and depth). Kept by a solver across calls,
/// so siblings and re-searches skip work already shown to fail. A collision needs two 64-bit keys to agree.
pub struct FailTable {
    v: Vec<u64>,
    mask: usize,
}
impl FailTable {
    pub fn new(bits: u32) -> FailTable {
        FailTable { v: vec![0; 1 << bits], mask: (1 << bits) - 1 }
    }
    #[inline]
    pub fn contains(&self, k: u64) -> bool {
        let k = k | 1;
        self.v[k as usize & self.mask] == k
    }
    #[inline]
    pub fn insert(&mut self, k: u64) {
        let k = k | 1;
        self.v[k as usize & self.mask] = k;
    }
    pub fn clear(&mut self) {
        self.v.iter_mut().for_each(|x| *x = 0);
    }
}

/// Default of `Vcf::capture_threats`, `Vct::capture_threats` and `ProveOpts::capture_threats`.
pub const CAPTURE_THREATS: bool = true;
/// Default of `Vcf::capture_opens` and `ProveOpts::capture_opens`: off, since the wider search costs about 3.4
/// times the CPU per df-pn step and did not prove more on balance (docs/solving-strategies.md).
pub const CAPTURE_OPENS: bool = false;

/// A17 (src/qmemo.rs): the caller's kind of a solver question, set with `Vcf::kind` before a call. Only the
/// `qmemo-stats` counters read it; without that feature `kind` does nothing.
pub const QK_OTHER: u8 = 0;
pub const QK_HIDDEN: u8 = 1;
pub const QK_TERM_OR: u8 = 2;
pub const QK_TERM_AND: u8 = 3;
pub const QK_PASS: u8 = 4;
pub const QK_MUSTDEF: u8 = 5;
pub const QK_B14: u8 = 6;
pub const QK_NAMES: [&str; 7] = ["other", "hidden", "terminal-or", "terminal-and", "pass-zone", "must-defend", "b14"];

/// Continuous-four solver. With `capture_threats` the attacker's forcing moves are every move after which it
/// wins at once: fours, and (one capture from a capture win) moves threatening a capture, plus, from three
/// captures (at any count with `capture_opens`), any capture that leaves such a threat (a capture that opens a
/// four, or a fourth capture with another capture to come). The defender's answers to a threat are then the five cells, the attacker's capture cells (when it has four
/// captures), every capture of its own, and any win of its own. That set is complete: a move outside it captures
/// nothing and occupies no five or capture cell, so every winning move the attacker had is still there.
pub struct Vcf {
    pub nodes: u64,
    pub limit: u64,
    failed: FailTable,
    /// cells the last successful proof depended on (read with `zone()`; changed only through `zone_push`,
    /// `zone_add` and `zone_truncate`, which keep `zcount`)
    zone: Vec<u16>,
    /// `zcount`: how many times each cell occurs in `zone` (the membership test of `zone_add`)
    #[cfg(feature = "zcount")]
    zcount: [u32; SIZE],
    /// `zcount`: a capturing reply's zone note, read by `defend_bb` while the reply is made (`note_reply_scan_bb`):
    /// the cells `note_reply_bb` would add after r, in order, and the stones r captured (`zr_caps[..zr_nc]`)
    #[cfg(feature = "zcount")]
    zr_cells: Vec<u16>,
    #[cfg(feature = "zcount")]
    zr_caps: [u16; 16],
    #[cfg(feature = "zcount")]
    zr_nc: usize,
    /// the cells of `zone` the proof tree plays: the attacker's moves (fours and the winning moves), and the
    /// defender's replies, over every branch (with repeats; dfpn/zone.rs uses them)
    pub zone_att: Vec<u16>,
    pub zone_def: Vec<u16>,
    record: bool,
    /// count capture threats (and captures that leave a threat) as forcing moves, see above
    pub capture_threats: bool,
    /// with `capture_threats`: try captures as forcing moves at any capture count (they force when they open a
    /// four); false: only from three captures, so with fewer the search is the fours-only one
    pub capture_opens: bool,
    /// attacker moves in the current proof tree that are not fours (capture threats, captures)
    ct_used: u32,
    /// `cap-hint` (A16): the defender's capture slots before the attacker's move, set by `attack_bb` just before
    /// it makes the move and calls `defend_bb`, which takes it at once
    #[cfg(feature = "cap-hint")]
    cap_hint: Option<u128>,
    /// after a successful `solve`/`solve_zone`: how many attacker moves of its proof tree are not fours
    pub last_ct: u32,
    /// make and undo moves with `Position::make_light` / `undo_light` (on by default): the solver reads neither
    /// `line` (move ordering uses `line_fresh`) nor `near`, so the search is the same move for move, only faster.
    /// Off: the full make/undo (tests/vcf_light.rs checks the two agree)
    pub light: bool,
    /// per-ply move buffers (feature `bitboard`: no heap allocation per node)
    #[cfg(feature = "bitboard")]
    bufs: Vec<VBuf>,
    /// hot-a4: reusable move lists and the line table (line of the node at ply k in `pv[k]`)
    #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
    pool16: Vec<Vec<u16>>,
    #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
    poolms: Vec<Vec<(u16, f64, bool)>>,
    #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
    pv: Vec<Vec<usize>>,
    /// hot-a7: results of `solve` / `solve_zone` by exact position key, depth, limit and mode
    #[cfg(feature = "hot-a7")]
    cache: Vec<CacheEntry>,
    #[cfg(feature = "hot-a7")]
    pub cache_hits: u64,
    #[cfg(feature = "hot-a7")]
    pub cache_misses: u64,
    /// cells tried first at every attacker node, in this order (the rest keep their order after them); empty: no
    /// hint. Only the order of a complete search changes, so a line found is still a proof (twin.rs's four-line
    /// hint: a template's line, mapped)
    pub hint: Vec<u16>,
    /// `solve_zone_avoiding` (B14): cells where the attacker may not play a forcing move (bit c: cell c), and the
    /// salt of the failure table's keys under that restriction (a restricted search fails where a free one may
    /// not, so its failures are keyed apart, by the position as it stands: the set is not symmetric)
    forbid: [u64; 10],
    forbid_salt: u64,
    /// `qmemo-stats` (A17): the kind of the next call (`QK_*`), reset after it
    #[cfg(feature = "qmemo-stats")]
    qkind: u8,
    /// `vleaf-stats`: how the last `attack_bb` call exited (`vleaf::EX_*`)
    #[cfg(feature = "vleaf-stats")]
    vexit: u8,
}

/// Move lists of one ply of the bitboard search, kept across calls.
#[cfg(feature = "bitboard")]
#[derive(Default)]
struct VBuf {
    mv: Vec<u16>,
    ex: Vec<u16>,
    #[cfg(not(feature = "fusedkey"))]
    ms: Vec<(u16, f64, bool)>,
    /// `fusedkey`: the attacker's moves as `(move_key_bb << 1) | extra` (extra: not a four), sorted descending
    #[cfg(feature = "fusedkey")]
    mk: Vec<i64>,
    /// the winning line found at this ply (valid after a call at this ply returned true)
    line: Vec<usize>,
}

#[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
#[path = "threat_hot.rs"]
mod hot;

/// A18 M2 (docs/lab/a18-vleaf.md): virtual leaf children at the bitboard solver's defender nodes (`vleaf`) and the
/// census of the children's exits (`vleaf-stats`).
#[cfg(all(feature = "bitboard", any(feature = "vleaf", feature = "vleaf-stats")))]
#[path = "threat_vleaf.rs"]
mod vleaf;
#[cfg(all(feature = "bitboard", any(feature = "vleaf", feature = "vleaf-stats")))]
pub use vleaf::vleaf_report;
#[cfg(all(feature = "vleaf", any(feature = "hot-a6", feature = "cap-hint")))]
compile_error!("vleaf is built on the plain answer list: without hot-a6 and cap-hint");

/// `vleaf-stats`: notes how `attack_bb` exits (`vleaf::EX_*`), read by its caller right after the call.
#[allow(unused_macros)]
macro_rules! vexit {
    ($s:expr, $e:ident) => {
        #[cfg(feature = "vleaf-stats")]
        {
            $s.vexit = vleaf::$e;
        }
    };
}

/// hot-a7: one cached VCF result (`key` 0: empty).
#[cfg(feature = "hot-a7")]
#[derive(Default)]
struct CacheEntry {
    key: u64,
    found: bool,
    last_ct: u32,
    line: Vec<usize>,
    zone: Vec<u16>,
    zone_att: Vec<u16>,
    zone_def: Vec<u16>,
}
#[cfg(feature = "hot-a7")]
const CACHE_BITS: u32 = 13;

/// hot-a7: cache counters printed when a solver is dropped, if PENTE_A7_STATS is set.
#[cfg(feature = "hot-a7")]
impl Drop for Vcf {
    fn drop(&mut self) {
        if self.cache_hits + self.cache_misses > 0 && std::env::var_os("PENTE_A7_STATS").is_some() {
            eprintln!("a7 vcf cache: {} hits, {} misses (limit {})", self.cache_hits, self.cache_misses, self.limit);
        }
    }
}

/// hot-a6: whether stone s (the attacker's, att) takes part in an attacker threat to win at once: it lies in a
/// window of 4 attacker stones and no defender stone, or (with `ct`: the attacker has four captures) it flanks a
/// defender pair it can capture (s D D empty).
#[cfg(feature = "hot-a6")]
#[cfg_attr(feature = "bitboard", allow(dead_code))]
#[inline]
fn threat_stone(pos: &Position, s: usize, att: u8, ct: bool) -> bool {
    let t = tables();
    let def = 3 - att;
    let (ca, cd) = (&pos.cnt[att as usize], &pos.cnt[def as usize]);
    let (a, b) = (t.cw_start[s] as usize, t.cw_start[s + 1] as usize);
    for &w in &t.cell_wins[a..b] {
        if ca[w as usize] == 4 && cd[w as usize] == 0 {
            return true;
        }
    }
    if ct {
        let bd = &pos.board;
        for d in DIRS8 {
            let (c1, c2, c3) = ((s as isize + d) as usize, (s as isize + 2 * d) as usize, (s as isize + 3 * d) as usize);
            if bd[c1] == def && bd[c2] == def && bd[c3] == EMPTY {
                return true;
            }
        }
    }
    false
}

/// hot-a6: whether the defender's (`pos.to_move`) answer r to the attacker's threat is a capture that cannot stop
/// it: r is none of the `front` cells (five cells, and the attacker's capture cells), and no capture r makes takes
/// a stone of a threat. Then every attacker threat survives r and the attacker wins at once after it, so `attack`
/// would only count a node and return the win (a line of 2, never longer than the first answer's). Exact for the
/// non-recording search: the caller counts that node and checks the limit instead.
#[cfg(feature = "hot-a6")]
#[cfg_attr(feature = "bitboard", allow(dead_code))]
#[inline]
fn trivial_answer(pos: &Position, r: usize, front: &[u16], capture_threats: bool) -> bool {
    if front.contains(&(r as u16)) {
        return false;
    }
    let def = pos.to_move;
    let att = 3 - def;
    let ct = capture_threats && pos.captures[att as usize] >= 4;
    let b = &pos.board;
    let mut pairs = 0;
    for d in DIRS8 {
        let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
        if b[c1] == att && b[c2] == att && b[c3] == def {
            if threat_stone(pos, c1, att, ct) || threat_stone(pos, c2, att, ct) {
                return false;
            }
            pairs += 1;
        }
    }
    // a capture that reaches five captures wins for the defender (a double capture from three, which
    // `winning_move` does not look for)
    pos.captures[def as usize] as i32 + pairs < 5
}

/// hot-a6 on the line words (feature `bitboard`; `cnt` is stale under `make_bb`): `threat_stone`.
#[cfg(all(feature = "hot-a6", feature = "bitboard"))]
#[inline]
fn threat_stone_bb(pos: &Position, s: usize, att: u8, ct: bool) -> bool {
    let t = tables();
    let def = 3 - att;
    let (a, b) = (t.cw_start[s] as usize, t.cw_start[s + 1] as usize);
    for &w in &t.cell_wins[a..b] {
        if pos.window_counts_bb(att, w as usize) == (4, 0) {
            return true;
        }
    }
    if ct {
        let bd = &pos.board;
        for d in DIRS8 {
            let (c1, c2, c3) = ((s as isize + d) as usize, (s as isize + 2 * d) as usize, (s as isize + 3 * d) as usize);
            if bd[c1] == def && bd[c2] == def && bd[c3] == EMPTY {
                return true;
            }
        }
    }
    false
}

/// hot-a6 on the line words: `trivial_answer`.
#[cfg(all(feature = "hot-a6", feature = "bitboard"))]
#[inline]
fn trivial_answer_bb(pos: &Position, r: usize, front: &[u16], capture_threats: bool) -> bool {
    if front.contains(&(r as u16)) {
        return false;
    }
    let def = pos.to_move;
    let att = 3 - def;
    let ct = capture_threats && pos.captures[att as usize] >= 4;
    let b = &pos.board;
    let mut pairs = 0;
    for d in DIRS8 {
        let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
        if b[c1] == att && b[c2] == att && b[c3] == def {
            if threat_stone_bb(pos, c1, att, ct) || threat_stone_bb(pos, c2, att, ct) {
                return false;
            }
            pairs += 1;
        }
    }
    pos.captures[def as usize] as i32 + pairs < 5
}

/// hot-a6 self-check (env PENTE_A6_CHECK): plays a skipped answer and confirms the attacker then wins at once.
#[cfg(feature = "hot-a6")]
#[cfg_attr(feature = "bitboard", allow(dead_code))]
pub(crate) fn a6_check(pos: &mut Position, r: usize, light: bool) -> bool {
    if !a6_check_on() {
        return false;
    }
    if light { pos.make_light(r) } else { pos.make(r) }
    let ok = pos.winner == 0 && pos.winning_move(pos.to_move).is_some();
    if light { pos.undo_light() } else { pos.undo() }
    a6_report(pos, r, ok);
    true
}

#[cfg(feature = "hot-a6")]
#[inline]
fn a6_check_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("PENTE_A6_CHECK").is_some())
}

#[cfg(feature = "hot-a6")]
fn a6_report(pos: &Position, r: usize, ok: bool) {
    if !ok {
        static BAD: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = BAD.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if n < 20 {
            let st: Vec<String> = (0..pos.n_stones).map(|i| { let c = pos.stones[i] as usize; format!("{}{}", pos.board[c], crate::board::cell_name(c)) }).collect();
            eprintln!("A6 MISMATCH reply {} to_move {} winner {} caps {:?} stones {}", crate::board::cell_name(r), pos.to_move, pos.winner, pos.captures, st.join(" "));
        }
    }
}

/// hot-a6: `threat_answers` (the same list in the same order, `out` empty on entry), returning how many leading
/// entries are five cells or attacker capture cells (the rest are the defender's own captures).
#[cfg(feature = "hot-a6")]
pub fn threat_answers_front(pos: &Position, capture_threats: bool, out: &mut Vec<u16>) -> usize {
    let def = pos.to_move;
    let att = 3 - def;
    pos.five_cells(att, out);
    let ct = capture_threats && pos.captures[att as usize] >= 4;
    if ct {
        pos.capture_moves(att, out);
        dedup_first(out);
    }
    let front = out.len();
    pos.capture_moves(def, out);
    if ct {
        dedup_first(out);
    }
    front
}

/// Keeps the first occurrence of each cell, in order (no allocation).
#[cfg(any(feature = "hot-a4", feature = "hot-a6"))]
fn dedup_first(out: &mut Vec<u16>) {
    let mut k = 0;
    for i in 0..out.len() {
        let c = out[i];
        if !out[..k].contains(&c) {
            out[k] = c;
            k += 1;
        }
    }
    out.truncate(k);
}

fn depth_key(key: u64, d: i32) -> u64 {
    key ^ (d as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

/// Cells where p threatens to capture: an empty flank of a pair of the other colour whose other flank is empty
/// too (a pair flanked by p on one side is already a capture). With four captures, a threat to win. Appended,
/// deduplicated against what this call added.
pub fn capture_threat_moves(pos: &Position, p: u8, out: &mut Vec<u16>) {
    let o = 3 - p;
    let b = &pos.board;
    let start = out.len();
    for i in 0..pos.n_stones {
        let a = pos.stones[i] as usize;
        if b[a] != o {
            continue;
        }
        for d in DIRS4 {
            if b[(a as isize + d) as usize] != o {
                continue;
            }
            let (f1, f2) = ((a as isize - d) as usize, (a as isize + 2 * d) as usize);
            if b[f1] == EMPTY && b[f2] == EMPTY {
                for f in [f1 as u16, f2 as u16] {
                    if !out[start..].contains(&f) {
                        out.push(f);
                    }
                }
            }
        }
    }
}

/// Whether p, the attacker, could win at once if it were to move (a five, or with four captures its fifth).
#[inline]
pub fn has_threat(pos: &Position, p: u8, capture_threats: bool) -> bool {
    pos.n4(p) > 0 || (capture_threats && pos.captures[p as usize] >= 4 && pos.find_capture(p).is_some())
}

/// The defender's (`pos.to_move`) answers to the attacker's threats: every five cell, the attacker's capture
/// cells when it has four captures (`capture_threats`), and every capture of the defender. Complete: any other
/// move captures nothing and occupies none of the attacker's winning cells, so they all stay winning.
pub fn threat_answers(pos: &Position, capture_threats: bool, out: &mut Vec<u16>) {
    let def = pos.to_move;
    let att = 3 - def;
    pos.five_cells(att, out);
    let ct = capture_threats && pos.captures[att as usize] >= 4;
    if ct {
        pos.capture_moves(att, out);
    }
    pos.capture_moves(def, out);
    #[cfg(feature = "hot-a4")]
    if ct {
        dedup_first(out);
    }
    #[cfg(not(feature = "hot-a4"))]
    if ct {
        let mut seen: Vec<u16> = Vec::with_capacity(out.len());
        out.retain(|&c| {
            let new = !seen.contains(&c);
            seen.push(c);
            new
        });
    }
}

/// Cells where p makes a four (an empty cell of a window holding 3 of p and none of the other).
pub fn four_moves(pos: &Position, p: u8, out: &mut Vec<u16>) {
    let t = tables();
    let (cm, co) = (&pos.cnt[p as usize], &pos.cnt[3 - p as usize]);
    if pos.kc[p as usize][3] == 0 {
        return;
    }
    let start = out.len();
    for i in 0..pos.n_stones {
        let s = pos.stones[i] as usize;
        if pos.board[s] != p {
            continue;
        }
        let (a, b) = (t.cw_start[s] as usize, t.cw_start[s + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let w = w as usize;
            if cm[w] != 3 || co[w] != 0 {
                continue;
            }
            for &c in &t.win_cells[w] {
                if pos.board[c as usize] == EMPTY && !out[start..].contains(&c) {
                    out.push(c);
                }
            }
        }
    }
}

impl Vcf {
    pub fn new(limit: u64) -> Vcf {
        Vcf::with_bits(limit, 10)
    }
    /// With a failure table of 2^bits entries (keep one Vcf across many calls with a large table).
    pub fn with_bits(limit: u64, bits: u32) -> Vcf {
        Vcf {
            nodes: 0,
            limit,
            failed: FailTable::new(bits),
            zone: Vec::new(),
            #[cfg(feature = "zcount")]
            zcount: [0; SIZE],
            #[cfg(feature = "zcount")]
            zr_cells: Vec::new(),
            #[cfg(feature = "zcount")]
            zr_caps: [0; 16],
            #[cfg(feature = "zcount")]
            zr_nc: 0,
            zone_att: Vec::new(),
            zone_def: Vec::new(),
            record: false,
            capture_threats: CAPTURE_THREATS,
            capture_opens: CAPTURE_OPENS,
            ct_used: 0,
            #[cfg(feature = "cap-hint")]
            cap_hint: None,
            last_ct: 0,
            light: true,
            #[cfg(feature = "bitboard")]
            bufs: Vec::new(),
            #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
            pool16: Vec::new(),
            #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
            poolms: Vec::new(),
            #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
            pv: Vec::new(),
            #[cfg(feature = "hot-a7")]
            cache: Vec::new(),
            #[cfg(feature = "hot-a7")]
            cache_hits: 0,
            #[cfg(feature = "hot-a7")]
            cache_misses: 0,
            hint: Vec::new(),
            forbid: [0; 10],
            forbid_salt: 0,
            #[cfg(feature = "qmemo-stats")]
            qkind: QK_OTHER,
            #[cfg(feature = "vleaf-stats")]
            vexit: 0,
        }
    }

    /// Tags the next call with its caller's kind (`QK_*`; A17 counters, feature `qmemo-stats`; else nothing).
    #[inline(always)]
    pub fn kind(&mut self, k: u8) -> &mut Vcf {
        #[cfg(feature = "qmemo-stats")]
        {
            self.qkind = k;
        }
        let _ = k;
        self
    }
    /// Forgets every failed search (diagnostics: a cold failure table, as a fresh solver).
    pub fn clear_failed(&mut self) {
        self.failed.clear();
    }

    /// The same solver with capture threats on or off (builder style).
    pub fn with_capture_threats(mut self, on: bool) -> Vcf {
        self.capture_threats = on;
        self
    }
    /// The same solver with `capture_opens` on or off (builder style).
    pub fn with_capture_opens(mut self, on: bool) -> Vcf {
        self.capture_opens = on;
        self
    }
    /// The same solver with light make/undo on or off (builder style).
    pub fn with_light(mut self, on: bool) -> Vcf {
        self.light = on;
        self
    }

    /// The search's make and undo: light or full, by `light`. A make_light is always undone by undo_light
    /// (`light` does not change during a call).
    #[inline(always)]
    fn make(&self, pos: &mut Position, c: usize) {
        #[cfg(feature = "bitboard")]
        if self.light {
            pos.make_bb(c);
            return;
        }
        if self.light { pos.make_light(c) } else { pos.make(c) }
    }
    #[inline(always)]
    fn undo(&self, pos: &mut Position) {
        #[cfg(feature = "bitboard")]
        if self.light {
            pos.undo_bb();
            return;
        }
        if self.light { pos.undo_light() } else { pos.undo() }
    }

    /// The root call of a search (R: with the attacker's moves restricted, `solve_zone_avoiding`).
    #[inline]
    fn run<const R: bool>(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<usize>> {
        #[cfg(feature = "bitboard")]
        return if self.attack_bb::<R>(pos, max_moves, 0) { Some(self.bufs[0].line.clone()) } else { None };
        // hot-a4: the allocation-free `attack_h` (the same search; superseded by the bitboard search). It knows no
        // restriction, so a restricted search (B14) takes `attack`
        #[cfg(all(feature = "hot-a4", not(feature = "bitboard")))]
        if !R {
            return if self.attack_h(pos, max_moves, 0) { Some(self.pv[0].clone()) } else { None };
        }
        #[cfg(not(feature = "bitboard"))]
        self.attack::<R>(pos, max_moves)
    }

    /// Whether a restricted search (`solve_zone_avoiding`) may not play a forcing move on c.
    #[inline(always)]
    fn forbidden(&self, c: usize) -> bool {
        (self.forbid[c >> 6] >> (c & 63)) & 1 != 0
    }
    /// The failure table's key of `pos` at `depth`: by the canonical key, or under a restriction by the position
    /// as it stands, salted with the restriction.
    #[inline(always)]
    fn fail_key<const R: bool>(&self, pos: &Position, depth: i32) -> u64 {
        if R { depth_key(pos.keys[0] ^ self.forbid_salt, depth) } else { depth_key(pos.canon_key(), depth) }
    }

    fn finish(&mut self, r: &Option<Vec<usize>>) {
        self.last_ct = if r.is_some() { self.ct_used } else { 0 };
    }

    /// A winning line for the side to move by continuous fours, within `max_moves` attacker moves.
    pub fn solve(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<usize>> {
        #[cfg(feature = "hot-a7")]
        if let Some(r) = self.cache_get(pos, max_moves, false) {
            return r;
        }
        #[cfg(feature = "qmemo-stats")]
        let q0 = crate::qmemo::now();
        self.nodes = 0;
        self.ct_used = 0;
        let r = self.run::<false>(pos, max_moves);
        self.finish(&r);
        #[cfg(feature = "hot-a7")]
        self.cache_put(pos, max_moves, false, &r);
        #[cfg(feature = "qmemo-stats")]
        self.qnote::<false>(pos, max_moves, false, &r, q0);
        r
    }

    /// As `solve`, also collecting the cells the proof tree depends on into `zone`.
    pub fn solve_zone(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<usize>> {
        self.solve_zone_gen::<false>(pos, max_moves)
    }

    /// As `solve_zone`, with the attacker's forcing moves (fours, captures, capture threats; not the winning
    /// moves) kept off the cells of `forbid` (bit c: cell c) at every attacker node (B14: a second line whose
    /// zone differs from the first). Every line found is an ordinary continuous-four proof (the defender still
    /// gets every answer), so its zone means what `solve_zone`'s means; only lines are lost. `salt` keys this
    /// restriction's failures apart from others' (any value that differs between restrictions; not 0).
    pub fn solve_zone_avoiding(&mut self, pos: &mut Position, max_moves: i32, forbid: &[u64; 10], salt: u64) -> Option<Vec<usize>> {
        self.forbid = *forbid;
        self.forbid_salt = salt;
        self.solve_zone_gen::<true>(pos, max_moves)
    }

    fn solve_zone_gen<const R: bool>(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<usize>> {
        // hot-a7: the cache knows no restriction, so restricted searches (B14) neither read nor fill it
        #[cfg(feature = "hot-a7")]
        if !R {
            if let Some(r) = self.cache_get(pos, max_moves, true) {
                return r;
            }
        }
        #[cfg(feature = "qmemo-stats")]
        let q0 = crate::qmemo::now();
        self.zone_truncate(0);
        self.zone_att.clear();
        self.zone_def.clear();
        self.nodes = 0;
        self.ct_used = 0;
        self.record = true;
        let r = self.run::<R>(pos, max_moves);
        self.record = false;
        if r.is_none() {
            self.zone_truncate(0);
            self.zone_att.clear();
            self.zone_def.clear();
        }
        self.finish(&r);
        #[cfg(feature = "hot-a7")]
        if !R {
            self.cache_put(pos, max_moves, true, &r);
        }
        #[cfg(feature = "qmemo-stats")]
        self.qnote::<R>(pos, max_moves, true, &r, q0);
        r
    }

    /// A17: the key of this question (src/qmemo.rs): the exact position and every parameter that can change the
    /// answer (`self.limit`, `self.hint`, `self.forbid_salt` as set for the call).
    #[cfg(feature = "qmemo-stats")]
    #[inline]
    fn qkey<const R: bool>(&self, pos: &Position, depth: i32, record: bool) -> u64 {
        let flags = record as u64
            | (self.capture_threats as u64) << 1
            | (self.capture_opens as u64) << 2
            | (self.light as u64) << 3
            | (R as u64) << 4
            | (pos.tournament as u64) << 5;
        let pk = if pos.tournament { pos.keys[0] ^ crate::qmemo::mix(pos.move_count as u64 + 77) } else { pos.keys[0] };
        crate::qmemo::qkey(pk, depth, self.limit, flags, if R { self.forbid_salt } else { 0 }, &self.hint)
    }

    /// `qmemo-stats`: counts this call (src/qmemo.rs) and resets the kind.
    #[cfg(feature = "qmemo-stats")]
    fn qnote<const R: bool>(&mut self, pos: &Position, depth: i32, record: bool, r: &Option<Vec<usize>>, q0: u64) {
        use crate::qmemo::mix;
        let cyc = crate::qmemo::now().wrapping_sub(q0);
        let q = self.qkey::<R>(pos, depth, record);
        // the line and the zone lists as they are; the zones as sets (what the zone callers read)
        let mut hl = 3u64;
        if let Some(l) = r {
            for &c in l {
                hl = mix(hl ^ c as u64);
            }
        }
        let mut hz = 5u64;
        if record {
            let mut t: Vec<u16> = Vec::new();
            for v in [&self.zone, &self.zone_att, &self.zone_def] {
                hl = mix(hl ^ 0x55);
                for &c in v.iter() {
                    hl = mix(hl ^ c as u64);
                }
                t.clear();
                t.extend_from_slice(v);
                t.sort_unstable();
                t.dedup();
                hz = mix(hz ^ 0x77);
                for &c in &t {
                    hz = mix(hz ^ c as u64);
                }
            }
        }
        crate::qmemo::note(self.qkind, q, cyc, r.is_some(), self.last_ct, self.nodes > self.limit, hz, hl);
        self.qkind = QK_OTHER;
    }

    #[cfg(feature = "hot-a7")]
    fn cache_key(&self, pos: &Position, depth: i32, record: bool) -> u64 {
        let mut k = pos.keys[0];
        k ^= (depth as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        k ^= self.limit.wrapping_add(7).wrapping_mul(0xC2B2_AE3D_27D4_EB4F);
        let flags = record as u64 | (self.capture_threats as u64) << 1 | (self.capture_opens as u64) << 2 | (pos.tournament as u64) << 3;
        k ^= (flags + 1).wrapping_mul(0x1656_67B1_9E37_79F9);
        if pos.tournament {
            k ^= (pos.move_count as u64 + 1).wrapping_mul(0x27D4_EB2F_1656_67C5);
        }
        k | 1
    }

    /// hot-a7: a cached result for this exact position, depth, limit and mode (with its zone and `last_ct`).
    #[cfg(feature = "hot-a7")]
    fn cache_get(&mut self, pos: &Position, depth: i32, record: bool) -> Option<Option<Vec<usize>>> {
        if self.cache.is_empty() {
            self.cache.resize_with(1 << CACHE_BITS, CacheEntry::default);
        }
        let k = self.cache_key(pos, depth, record);
        let e = &self.cache[(k >> 1) as usize & ((1 << CACHE_BITS) - 1)];
        if e.key != k {
            self.cache_misses += 1;
            return None;
        }
        self.cache_hits += 1;
        self.nodes = 0;
        self.last_ct = e.last_ct;
        if record {
            // `zcount`: the counts follow the zone
            #[cfg(feature = "zcount")]
            for &x in &self.zone {
                self.zcount[x as usize] -= 1;
            }
            self.zone.clone_from(&e.zone);
            #[cfg(feature = "zcount")]
            for &x in &self.zone {
                self.zcount[x as usize] += 1;
            }
            self.zone_att.clone_from(&e.zone_att);
            self.zone_def.clone_from(&e.zone_def);
        }
        Some(if e.found { Some(e.line.clone()) } else { None })
    }

    #[cfg(feature = "hot-a7")]
    fn cache_put(&mut self, pos: &Position, depth: i32, record: bool, r: &Option<Vec<usize>>) {
        let k = self.cache_key(pos, depth, record);
        let i = (k >> 1) as usize & ((1 << CACHE_BITS) - 1);
        let e = &mut self.cache[i];
        e.key = k;
        e.found = r.is_some();
        e.last_ct = self.last_ct;
        e.line.clear();
        if let Some(l) = r {
            e.line.extend_from_slice(l);
        }
        e.zone.clear();
        e.zone_att.clear();
        e.zone_def.clear();
        if record {
            e.zone.extend_from_slice(&self.zone);
            e.zone_att.extend_from_slice(&self.zone_att);
            e.zone_def.extend_from_slice(&self.zone_def);
        }
    }

    /// The cells the last successful `solve_zone` (or `solve_zone_avoiding`) depended on; empty after a failed one.
    #[inline]
    pub fn zone(&self) -> &Vec<u16> {
        &self.zone
    }

    /// Whether x is in `zone`. `zcount`: from the counts (debug builds: checked against the scan).
    #[inline(always)]
    fn zone_has(&self, x: u16) -> bool {
        #[cfg(feature = "zcount")]
        {
            let h = self.zcount[x as usize] != 0;
            debug_assert_eq!(h, self.zone.contains(&x), "zcount of {}", cell_name(x as usize));
            h
        }
        #[cfg(not(feature = "zcount"))]
        self.zone.contains(&x)
    }
    /// Appends x to `zone` (repeats allowed).
    #[inline(always)]
    fn zone_push(&mut self, x: u16) {
        #[cfg(feature = "zcount")]
        {
            self.zcount[x as usize] += 1;
        }
        self.zone.push(x);
    }
    /// Appends x to `zone` unless it is there.
    #[inline(always)]
    fn zone_add(&mut self, x: u16) {
        if !self.zone_has(x) {
            self.zone_push(x);
        }
    }
    /// `zone.truncate(zl)`.
    #[inline]
    fn zone_truncate(&mut self, zl: usize) {
        #[cfg(feature = "zcount")]
        if zl < self.zone.len() {
            for &x in &self.zone[zl..] {
                self.zcount[x as usize] -= 1;
            }
        }
        self.zone.truncate(zl);
        #[cfg(all(feature = "zcount", debug_assertions))]
        self.check_zcount();
    }
    /// `zcount`, debug builds: the counts against a recount of `zone`.
    #[cfg(all(feature = "zcount", debug_assertions))]
    fn check_zcount(&self) {
        let mut c = [0u32; SIZE];
        for &x in &self.zone {
            c[x as usize] += 1;
        }
        if let Some(x) = (0..SIZE).find(|&x| c[x] != self.zcount[x]) {
            panic!("zcount of {} is {}, the zone holds it {} times", cell_name(x), self.zcount[x], c[x]);
        }
    }

    fn add(&mut self, x: usize) {
        self.zone_add(x as u16);
    }

    fn note_window_cells(&mut self, pos: &Position, c: usize, p: u8) {
        // every cell of every window through c that holds ≥3 of p and none of the other: those are the lines the
        // proof used, and a defender stone on any of them could spoil it (capture-sensitive cells: see
        // `note_attacker_move` and `note_defender_node`)
        let t = tables();
        let (cm, co) = (&pos.cnt[p as usize], &pos.cnt[3 - p as usize]);
        let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let w = w as usize;
            if cm[w] >= 3 && co[w] == 0 {
                for &x in &t.win_cells[w] {
                    self.zone_add(x);
                }
            }
        }
    }

    /// Zone cells for the attacker's four `m` (p = attacker, `pos` before the move): m, its windows, and every
    /// cell where a defender stone would be captured by m together with a defender stone already there (m X D A or
    /// m D X A): such a capture empties the other stone's cell, which can open a capture for the defender.
    fn note_attacker_move(&mut self, pos: &Position, m: usize, p: u8) {
        self.add(m);
        self.note_window_cells(pos, m, p);
        let b = &pos.board;
        let o = 3 - p;
        for d in DIRS8 {
            let (c1, c2, c3) = ((m as isize + d) as usize, (m as isize + 2 * d) as usize, (m as isize + 3 * d) as usize);
            if b[c3] != p {
                continue;
            }
            if b[c1] == EMPTY && b[c2] == o {
                self.add(c1);
            } else if b[c1] == o && b[c2] == EMPTY {
                self.add(c2);
            }
        }
    }

    /// Zone cells for a defender node of the proof (`pos` with the defender to move, p = attacker): both flanks of
    /// every attacker pair whose flanks are empty (or one empty, the other the defender's). A defender stone on one
    /// flank would let the defender capture the pair by playing the other, a reply the proof never met. This covers
    /// pairs the line forms (a four next to an attacker stone, in any direction) and pairs it exposes (the third
    /// stone of a line taken by a defender capture), not only the pairs on the board at the start.
    fn note_defender_node(&mut self, pos: &Position, p: u8) {
        let b = &pos.board;
        let def = 3 - p;
        for i in 0..pos.n_stones {
            let a = pos.stones[i] as usize;
            if b[a] != p {
                continue;
            }
            for d in DIRS4 {
                if b[(a as isize + d) as usize] != p {
                    continue;
                }
                let (f1, f2) = ((a as isize - d) as usize, (a as isize + 2 * d) as usize);
                if b[f1] == EMPTY && (b[f2] == EMPTY || b[f2] == def) {
                    self.add(f1);
                }
                if b[f2] == EMPTY && (b[f1] == EMPTY || b[f1] == def) {
                    self.add(f2);
                }
            }
        }
    }

    /// Zone cells for the defender's reply `r` (`pos` before it, the defender to move): r, and every empty cell of a
    /// window that holds, after r, 3+ defender stones and no attacker stone, where one more defender stone would make
    /// a defender four (or five) that stops the attack. Windows through r, and windows through the attacker stones r
    /// captures: a capture can clear an attacker stone out of a line of defender stones.
    #[cfg_attr(any(feature = "bitboard", feature = "hot-a4"), allow(dead_code))]
    fn note_reply(&mut self, pos: &mut Position, r: usize) {
        let def = pos.to_move;
        let att = 3 - def;
        self.add(r);
        let t = tables();
        // r and the attacker stones it captures
        let mut cells = vec![r];
        for d in DIRS8 {
            let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
            if pos.board[c1] == att && pos.board[c2] == att && pos.board[c3] == def {
                cells.push(c1);
                cells.push(c2);
            }
        }
        self.make(pos, r);
        let (cd, ca) = (&pos.cnt[def as usize], &pos.cnt[att as usize]);
        let mut add = Vec::new();
        for &c in &cells {
            let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                if cd[w] >= 3 && ca[w] == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY {
                            add.push(x as usize);
                        }
                    }
                }
            }
        }
        self.undo(pos);
        for x in add {
            self.add(x);
        }
    }

    #[cfg_attr(feature = "bitboard", allow(dead_code))]
    fn attack<const R: bool>(&mut self, pos: &mut Position, depth: i32) -> Option<Vec<usize>> {
        self.nodes += 1;
        if self.nodes > self.limit {
            return None;
        }
        if pos.winner != 0 {
            // a finished game (reached through a null move): nothing to search
            return None;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if let Some(wm) = pos.winning_move(me) {
            if self.record {
                self.zone_push(wm as u16);
                self.zone_att.push(wm as u16);
                self.note_window_cells(pos, wm, me);
            }
            return Some(vec![wm]);
        }
        if depth <= 0 || pos.n4(opp) > 0 {
            return None;
        }
        let key = self.fail_key::<R>(pos, depth);
        if self.failed.contains(key) {
            return None;
        }
        let mut mv = Vec::with_capacity(16);
        four_moves(pos, me, &mut mv);
        let nf = mv.len();
        if self.capture_threats {
            // captures (one may open a four, or be the fourth capture with another to come) and, one capture
            // from a capture win, capture threats; `defend` drops those that leave no threat. Below three
            // captures, without `capture_opens`, this adds nothing and the search is the fours-only one
            let mut ex = Vec::new();
            if self.capture_opens || pos.captures[me as usize] >= 3 {
                pos.capture_moves(me, &mut ex);
            }
            if pos.captures[me as usize] >= 4 {
                capture_threat_moves(pos, me, &mut ex);
            }
            for c in ex {
                if !mv.contains(&c) {
                    mv.push(c);
                }
            }
        }
        // ties broken by cell, not by the canonical orientation: a stone far away must not change which line
        // is found (proof replay relies on nearby positions giving the same zones). Under light make/undo
        // `pos.line` is stale: the window part of the score is recomputed from the window counts (the same value)
        let light = self.light;
        let mut ms: Vec<(u16, f64, bool)> = mv
            .iter()
            .enumerate()
            .filter(|&(_, &c)| pos.is_legal(c as usize) && !(R && self.forbidden(c as usize)))
            .map(|(i, &c)| {
                let c = c as usize;
                let s = if light { move_score_line(pos, c, me, pos.line_fresh(me, c)) } else { move_score(pos, c, me) };
                (c as u16, s - c as f64 * 1e-6, i >= nf)
            })
            .collect();
        ms.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        if !self.hint.is_empty() {
            // stable: the hinted cells first, in hint order, then the rest as scored
            let h = &self.hint;
            ms.sort_by_key(|x| h.iter().position(|&c| c == x.0).unwrap_or(usize::MAX));
        }
        for (m, _, extra) in ms {
            let m = m as usize;
            let (zl, za, zd) = (self.zone.len(), self.zone_att.len(), self.zone_def.len());
            let cl = self.ct_used;
            self.make(pos, m);
            let r = self.defend::<R>(pos, depth - 1);
            self.undo(pos);
            if let Some(line) = r {
                if self.record {
                    self.note_attacker_move(pos, m, me);
                    self.zone_att.push(m as u16);
                }
                if extra {
                    self.ct_used += 1;
                }
                let mut out = vec![m];
                out.extend(line);
                return Some(out);
            }
            self.zone_truncate(zl);
            self.zone_att.truncate(za);
            self.zone_def.truncate(zd);
            self.ct_used = cl;
            if self.nodes > self.limit {
                return None;
            }
        }
        // a search that ran to the end failed whatever the zone bookkeeping: remember it in both modes
        self.failed.insert(key);
        None
    }

    #[cfg_attr(feature = "bitboard", allow(dead_code))]
    fn defend<const R: bool>(&mut self, pos: &mut Position, depth: i32) -> Option<Vec<usize>> {
        if pos.winner != 0 {
            return Some(vec![]);
        }
        let me = pos.to_move; // defender
        let opp = 3 - me;
        // the attacker's move must leave it a win at once (a four, or with capture threats its fifth capture)
        if pos.winning_move(me).is_some() || !has_threat(pos, opp, self.capture_threats) {
            return None;
        }
        let mut mv = Vec::with_capacity(8);
        #[cfg(feature = "hot-a6")]
        let front = if self.record { usize::MAX } else { threat_answers_front(pos, self.capture_threats, &mut mv) };
        #[cfg(feature = "hot-a6")]
        if self.record {
            threat_answers(pos, self.capture_threats, &mut mv);
        }
        #[cfg(not(feature = "hot-a6"))]
        threat_answers(pos, self.capture_threats, &mut mv);
        let mut longest: Option<Vec<usize>> = None;
        for (_i, &r) in mv.iter().enumerate() {
            let r = r as usize;
            #[cfg(feature = "hot-a6")]
            if _i >= front && longest.is_some() && trivial_answer(pos, r, &mv[..front], self.capture_threats) {
                // `attack` would count a node and find the attacker's win at once: a line of 2, not longer. The
                // stone list is left as the make / undo would leave it (same search, node for node)
                if !a6_check(pos, r, self.light) {
                    pos.a6_stone_order(r);
                }
                self.nodes += 1;
                if self.nodes > self.limit {
                    return None;
                }
                continue;
            }
            self.make(pos, r);
            let line = self.attack::<R>(pos, depth);
            self.undo(pos);
            let line = line?;
            if self.record {
                // a defender stone placed elsewhere could turn this reply into a defender four
                self.note_reply(pos, r);
                self.zone_def.push(r as u16);
            }
            if longest.as_ref().is_none_or(|l| line.len() + 1 > l.len()) {
                let mut l = vec![r];
                l.extend(line);
                longest = Some(l);
            }
        }
        if self.record {
            // a defender stone placed elsewhere could add a capture to this node's replies
            self.note_defender_node(pos, opp);
        }
        longest
    }
}

/// The continuous-four search on the line words (feature `bitboard`): the same search as `attack` / `defend`,
/// node for node, with the board scans of fours and fives done on the line words, `make_bb` (no window counts)
/// and per-ply buffers instead of a heap allocation per node.
#[cfg(feature = "bitboard")]
impl Vcf {
    #[inline]
    fn take_buf(&mut self, ply: usize) -> VBuf {
        if self.bufs.len() <= ply {
            self.bufs.resize_with(ply + 1, VBuf::default);
        }
        std::mem::take(&mut self.bufs[ply])
    }
    #[inline]
    fn put_buf(&mut self, ply: usize, b: VBuf) {
        self.bufs[ply] = b;
    }

    /// `pos.winning_move(p)` from the line words.
    #[inline]
    fn winning_move_bb(pos: &Position, p: u8) -> Option<usize> {
        if pos.bb_n4(p) {
            return pos.first_five_cell_bb(p);
        }
        if pos.captures[p as usize] == 4 {
            return pos.find_capture_bb(p);
        }
        None
    }
    /// Whether p could win at once (`winning_move(p).is_some()`), without the cell.
    #[inline]
    fn can_win_bb(pos: &Position, p: u8) -> bool {
        pos.bb_n4(p) || (pos.captures[p as usize] == 4 && pos.has_capture_bb(p))
    }
    #[inline]
    fn has_threat_bb(pos: &Position, p: u8, capture_threats: bool) -> bool {
        pos.bb_n4(p) || (capture_threats && pos.captures[p as usize] >= 4 && pos.has_capture_bb(p))
    }
    /// `threat_answers` with the five cells from the line words (the same list). Returns how many leading entries
    /// are the attacker's five cells (`vleaf`).
    fn threat_answers_bb(pos: &Position, capture_threats: bool, out: &mut Vec<u16>) -> usize {
        let def = pos.to_move;
        let att = 3 - def;
        pos.five_cells_bb(att, out);
        let nf5 = out.len();
        let ct = capture_threats && pos.captures[att as usize] >= 4;
        if ct {
            pos.capture_moves_bb(att, out);
        }
        pos.capture_moves_bb(def, out);
        if ct {
            #[cfg(all(feature = "seendedup", debug_assertions))]
            let want = crate::bitboard::dedup_scan(out.iter().copied());
            // `seendedup`: repeats dropped by a bitset of the cells kept (the same list)
            #[cfg(feature = "seendedup")]
            let mut seen = crate::bitboard::CellSet::new();
            let mut k = 0;
            for i in 0..out.len() {
                let c = out[i];
                #[cfg(feature = "seendedup")]
                let new = seen.insert(c);
                #[cfg(not(feature = "seendedup"))]
                let new = !out[..k].contains(&c);
                if new {
                    out[k] = c;
                    k += 1;
                }
            }
            out.truncate(k);
            #[cfg(all(feature = "seendedup", debug_assertions))]
            debug_assert_eq!(*out, want, "threat_answers_bb");
        }
        nf5
    }

    /// `cap-hint` (A16): `threat_answers_bb` (the same list) when the last move, the attacker's at c, captured
    /// nothing and `before` holds the defender's capture slots of the position before it.
    #[cfg(feature = "cap-hint")]
    fn threat_answers_after_bb(pos: &Position, capture_threats: bool, out: &mut Vec<u16>, before: u128, c: usize) {
        let def = pos.to_move;
        let att = 3 - def;
        pos.five_cells_bb(att, out);
        let ct = capture_threats && pos.captures[att as usize] >= 4;
        if ct {
            pos.capture_moves_bb(att, out);
        }
        pos.capture_moves_after_bb(def, before, c, out);
        if ct {
            let mut k = 0;
            for i in 0..out.len() {
                let c = out[i];
                if !out[..k].contains(&c) {
                    out[k] = c;
                    k += 1;
                }
            }
            out.truncate(k);
        }
    }

    /// hot-a6: `threat_answers_bb` (the same list), returning how many leading entries are five cells or attacker
    /// capture cells (the rest are the defender's own captures).
    #[cfg(feature = "hot-a6")]
    fn threat_answers_bb_front(pos: &Position, capture_threats: bool, out: &mut Vec<u16>) -> usize {
        let def = pos.to_move;
        let att = 3 - def;
        pos.five_cells_bb(att, out);
        let ct = capture_threats && pos.captures[att as usize] >= 4;
        if ct {
            pos.capture_moves_bb(att, out);
            dedup_first(out);
        }
        let front = out.len();
        pos.capture_moves_bb(def, out);
        if ct {
            dedup_first(out);
        }
        front
    }

    fn note_window_cells_bb(&mut self, pos: &Position, c: usize, p: u8) {
        let t = tables();
        let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let w = w as usize;
            let (cm, co) = pos.window_counts_bb(p, w);
            if cm >= 3 && co == 0 {
                for &x in &t.win_cells[w] {
                    self.zone_add(x);
                }
            }
        }
    }

    fn note_attacker_move_bb(&mut self, pos: &Position, m: usize, p: u8) {
        self.add(m);
        self.note_window_cells_bb(pos, m, p);
        let b = &pos.board;
        let o = 3 - p;
        for d in DIRS8 {
            let (c1, c2, c3) = ((m as isize + d) as usize, (m as isize + 2 * d) as usize, (m as isize + 3 * d) as usize);
            if b[c3] != p {
                continue;
            }
            if b[c1] == EMPTY && b[c2] == o {
                self.add(c1);
            } else if b[c1] == o && b[c2] == EMPTY {
                self.add(c2);
            }
        }
    }

    fn note_reply_bb(&mut self, pos: &mut Position, r: usize) {
        let def = pos.to_move;
        let att = 3 - def;
        self.add(r);
        let t = tables();
        let mut cells = [0usize; 17];
        let mut nc = 1;
        cells[0] = r;
        for d in DIRS8 {
            let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
            if pos.board[c1] == att && pos.board[c2] == att && pos.board[c3] == def {
                cells[nc] = c1;
                cells[nc + 1] = c2;
                nc += 2;
            }
        }
        // `vleaf`: an answer that captures nothing, without the make (threat_vleaf.rs)
        #[cfg(feature = "vleaf")]
        if nc == 1 {
            self.note_quiet_reply_bb(pos, r, def);
            return;
        }
        #[cfg(feature = "vleaf-stats")]
        vleaf::bump(vleaf::C_REPLY_MAKE);
        self.make(pos, r);
        let mut add = Vec::new();
        for &c in &cells[..nc] {
            let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                let (cd, ca) = pos.window_counts_bb(def, w);
                if cd >= 3 && ca == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY {
                            add.push(x as usize);
                        }
                    }
                }
            }
        }
        self.undo(pos);
        for x in add {
            self.add(x);
        }
    }

    /// `zcount`: the scan half of `note_reply_bb` for the defender's reply r, with r made (`defend_bb`, after the
    /// child's search; its makes and undos are balanced, so the board and line words are those right after the make
    /// of r). Keeps the cells `note_reply_bb` would add after r, in its order, and the stones r captured (the top of
    /// the capture stack, in DIRS8 order: `note_reply_bb`'s `cells[1..]`).
    #[cfg(feature = "zcount")]
    fn note_reply_scan_bb(&mut self, pos: &Position, r: usize) {
        let def = 3 - pos.to_move;
        let t = tables();
        let caps = pos.last_captured_cells();
        self.zr_nc = caps.len();
        self.zr_caps[..caps.len()].copy_from_slice(caps);
        self.zr_cells.clear();
        for i in 0..=caps.len() {
            let c = if i == 0 { r } else { caps[i - 1] as usize };
            let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                let (cd, ca) = pos.window_counts_bb(def, w);
                if cd >= 3 && ca == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY {
                            self.zr_cells.push(x);
                        }
                    }
                }
            }
        }
    }

    /// `zcount`: `note_reply_bb(pos, r)` from the cells `note_reply_scan_bb` kept (r undone again): the same zone
    /// list, and the stone list reordered as `note_reply_bb`'s make and undo of r would leave it.
    #[cfg(feature = "zcount")]
    fn note_reply_kept_bb(&mut self, pos: &mut Position, r: usize) {
        self.zone_add(r as u16);
        pos.list_make_undo(r, &self.zr_caps[..self.zr_nc]);
        for i in 0..self.zr_cells.len() {
            let x = self.zr_cells[i];
            self.zone_add(x);
        }
    }

    /// `zcount`, debug builds: `note_reply_kept_bb` checked against `note_reply_bb` on a copy (zone list and the
    /// whole position, stone list included).
    #[cfg(feature = "zcount")]
    fn note_reply_kept_checked_bb(&mut self, pos: &mut Position, r: usize) {
        #[cfg(debug_assertions)]
        let (mut p2, z0) = (pos.clone(), self.zone.len());
        self.note_reply_kept_bb(pos, r);
        #[cfg(debug_assertions)]
        {
            ZR_CHECKS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let got = self.zone.clone();
            self.zone_truncate(z0);
            self.note_reply_bb(&mut p2, r);
            assert!(self.zone == got, "zcount: zone note of the reply {}: {got:?}, note_reply_bb {:?}", cell_name(r), self.zone);
            if let Some(d) = pos.state_diff(&p2, true) {
                panic!("zcount: the position after the zone note of the reply {} differs from note_reply_bb's in {d}", cell_name(r));
            }
        }
    }

    /// The buffers of `ply`, there from now on.
    #[inline]
    fn ensure_ply(&mut self, ply: usize) {
        if self.bufs.len() <= ply {
            self.bufs.resize_with(ply + 1, VBuf::default);
        }
    }

    /// `attack` on the line words. True: a win, its line in `self.bufs[ply].line` (no heap allocation per node).
    fn attack_bb<const R: bool>(&mut self, pos: &mut Position, depth: i32, ply: usize) -> bool {
        self.nodes += 1;
        if self.nodes > self.limit {
            vexit!(self, EX_LIMIT);
            return false;
        }
        if pos.winner != 0 {
            vexit!(self, EX_WINNER);
            return false;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if let Some(wm) = Self::winning_move_bb(pos, me) {
            if self.record {
                self.zone_push(wm as u16);
                self.zone_att.push(wm as u16);
                self.note_window_cells_bb(pos, wm, me);
            }
            self.ensure_ply(ply);
            let l = &mut self.bufs[ply].line;
            l.clear();
            l.push(wm);
            #[cfg(feature = "vleaf-stats")]
            {
                self.vexit = if pos.bb_n4(me) { vleaf::EX_FIVE } else { vleaf::EX_CAPWIN };
            }
            return true;
        }
        if depth <= 0 || pos.bb_n4(opp) {
            #[cfg(feature = "vleaf-stats")]
            {
                self.vexit = if depth <= 0 { vleaf::EX_DEPTH } else { vleaf::EX_FOUR };
            }
            return false;
        }
        let key = self.fail_key::<R>(pos, depth);
        if self.failed.contains(key) {
            vexit!(self, EX_FAIL);
            return false;
        }
        let won = self.attack_body_bb::<R>(pos, depth, ply, key);
        vexit!(self, EX_INTERIOR);
        won
    }

    /// `attack_bb` past its first exits (the node counted, no win at once, depth left, no four of the other side,
    /// `key` not a known failure): the forcing moves.
    #[inline(always)]
    fn attack_body_bb<const R: bool>(&mut self, pos: &mut Position, depth: i32, ply: usize, key: u64) -> bool {
        let me = pos.to_move;
        #[cfg(feature = "cap-hint")]
        let opp = 3 - me;
        let mut buf = self.take_buf(ply);
        buf.mv.clear();
        pos.four_moves_bb(me, &mut buf.mv);
        let nf = buf.mv.len();
        if self.capture_threats {
            buf.ex.clear();
            if self.capture_opens || pos.captures[me as usize] >= 3 {
                pos.capture_moves_bb(me, &mut buf.ex);
            }
            if pos.captures[me as usize] >= 4 {
                capture_threat_moves(pos, me, &mut buf.ex);
            }
            #[cfg(all(feature = "seendedup", debug_assertions))]
            let want = crate::bitboard::dedup_scan(buf.mv.iter().chain(buf.ex.iter()).copied());
            // `seendedup`: the fours are distinct; the extra moves join them unless already listed, by a bitset of the
            // cells listed (the same list)
            #[cfg(feature = "seendedup")]
            let mut seen = crate::bitboard::CellSet::new();
            #[cfg(feature = "seendedup")]
            for &c in &buf.mv {
                seen.insert(c);
            }
            for i in 0..buf.ex.len() {
                let c = buf.ex[i];
                #[cfg(feature = "seendedup")]
                let new = seen.insert(c);
                #[cfg(not(feature = "seendedup"))]
                let new = !buf.mv.contains(&c);
                if new {
                    buf.mv.push(c);
                }
            }
            #[cfg(all(feature = "seendedup", debug_assertions))]
            debug_assert_eq!(buf.mv, want, "attack_body_bb move list");
        }
        #[cfg(not(feature = "fusedkey"))]
        let nm = {
            buf.ms.clear();
            for (i, &c) in buf.mv.iter().enumerate() {
                let c = c as usize;
                if !pos.is_legal(c) || (R && self.forbidden(c)) {
                    continue;
                }
                let s = move_score_line(pos, c, me, pos.line_fresh_bb(me, c));
                buf.ms.push((c as u16, s - c as f64 * 1e-6, i >= nf));
            }
            // the keys are distinct (ties broken by cell), so this is the order of the stable sort in `attack`
            buf.ms.sort_unstable_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
            if !self.hint.is_empty() {
                // stable: the hinted cells first, in hint order, then the rest as scored (as in `attack`)
                let h = &self.hint;
                buf.ms.sort_by_key(|x| h.iter().position(|&c| c == x.0).unwrap_or(usize::MAX));
            }
            buf.ms.len()
        };
        // `fusedkey`: the same order from integer keys (score, then cell; bit 0 the extra flag), no board reads
        #[cfg(feature = "fusedkey")]
        let nm = {
            buf.mk.clear();
            for (i, &c) in buf.mv.iter().enumerate() {
                let c = c as usize;
                if !pos.is_legal(c) || (R && self.forbidden(c)) {
                    continue;
                }
                let k = pos.move_key_bb(me, c);
                debug_assert_eq!((k >> 10) as f64, move_score_line(pos, c, me, pos.line_fresh_bb(me, c)), "move_key_bb at {c}");
                buf.mk.push((k << 1) | (i >= nf) as i64);
            }
            buf.mk.sort_unstable_by(|a, b| b.cmp(a));
            if !self.hint.is_empty() {
                let h = &self.hint;
                buf.mk.sort_by_key(|&x| h.iter().position(|&c| c as usize == key_cell(x >> 1)).unwrap_or(usize::MAX));
            }
            buf.mk.len()
        };
        // `cap-hint`: the defender's capture slots here, scanned once for all the moves below
        #[cfg(feature = "cap-hint")]
        let mut dslots: Option<u128> = None;
        for k in 0..nm {
            #[cfg(not(feature = "fusedkey"))]
            let (m, _, extra) = buf.ms[k];
            #[cfg(feature = "fusedkey")]
            let (m, extra) = (key_cell(buf.mk[k] >> 1), buf.mk[k] & 1 != 0);
            let m = m as usize;
            let (zl, za, zd) = (self.zone.len(), self.zone_att.len(), self.zone_def.len());
            let cl = self.ct_used;
            #[cfg(feature = "cap-hint")]
            {
                self.cap_hint = Some(*dslots.get_or_insert_with(|| pos.capture_slots_bb(opp)));
            }
            #[cfg(feature = "vleaf-stats")]
            vleaf::bump(vleaf::C_ATT_MAKE);
            self.make(pos, m);
            let r = self.defend_bb::<R>(pos, depth - 1, ply + 1);
            self.undo(pos);
            if r {
                if self.record {
                    self.note_attacker_move_bb(pos, m, me);
                    self.zone_att.push(m as u16);
                }
                if extra {
                    self.ct_used += 1;
                }
                buf.line.clear();
                buf.line.push(m);
                buf.line.extend_from_slice(&self.bufs[ply + 1].line);
                self.put_buf(ply, buf);
                return true;
            }
            self.zone_truncate(zl);
            self.zone_att.truncate(za);
            self.zone_def.truncate(zd);
            self.ct_used = cl;
            if self.nodes > self.limit {
                self.put_buf(ply, buf);
                return false;
            }
        }
        self.put_buf(ply, buf);
        self.failed.insert(key);
        false
    }

    /// `defend` on the line words. True: every answer loses, the longest line in `self.bufs[ply].line`.
    fn defend_bb<const R: bool>(&mut self, pos: &mut Position, depth: i32, ply: usize) -> bool {
        // `cap-hint`: taken before anything can call `attack_bb` again
        #[cfg(feature = "cap-hint")]
        let hint = self.cap_hint.take();
        if pos.winner != 0 {
            self.ensure_ply(ply);
            self.bufs[ply].line.clear();
            return true;
        }
        let me = pos.to_move; // defender
        let opp = 3 - me;
        if Self::can_win_bb(pos, me) || !Self::has_threat_bb(pos, opp, self.capture_threats) {
            return false;
        }
        let mut buf = self.take_buf(ply);
        buf.mv.clear();
        #[cfg(feature = "hot-a6")]
        let front = if self.record { usize::MAX } else { Self::threat_answers_bb_front(pos, self.capture_threats, &mut buf.mv) };
        #[cfg(feature = "hot-a6")]
        if self.record {
            Self::threat_answers_bb(pos, self.capture_threats, &mut buf.mv);
        }
        #[cfg(all(not(feature = "hot-a6"), not(feature = "cap-hint")))]
        #[allow(unused_variables)]
        let nf5 = Self::threat_answers_bb(pos, self.capture_threats, &mut buf.mv);
        // `cap-hint`: the hint holds when the attacker's move (the last one) captured nothing
        #[cfg(all(not(feature = "hot-a6"), feature = "cap-hint"))]
        match hint.filter(|_| pos.move_count > 0 && pos.last_captured() == 0) {
            Some(b) => Self::threat_answers_after_bb(pos, self.capture_threats, &mut buf.mv, b, pos.hist[pos.move_count - 1] as usize),
            None => Self::threat_answers_bb(pos, self.capture_threats, &mut buf.mv),
        }
        // `vleaf`: the attacker's capture cells are among the answers when it has four captures (else every answer
        // after the five cells is a capture of the defender's)
        #[cfg(feature = "vleaf")]
        let (ct, caps4) = (self.capture_threats && pos.captures[opp as usize] >= 4, pos.captures[opp as usize] == 4);
        let mut found = false;
        for k in 0..buf.mv.len() {
            let r = buf.mv[k] as usize;
            // `zcount`: the zone note of this reply was read while it was made (`note_reply_scan_bb`)
            #[cfg(feature = "zcount")]
            let mut kept = false;
            #[cfg(feature = "hot-a6")]
            if k >= front && found && trivial_answer_bb(pos, r, &buf.mv[..front], self.capture_threats) {
                // `attack_bb` would count a node and find the attacker's win at once (a line of 2, not longer);
                // the stone list is left as the make / undo would leave it (same search, node for node)
                if a6_check_on() {
                    self.make(pos, r);
                    let ok = pos.winner == 0 && Self::can_win_bb(pos, pos.to_move);
                    self.undo(pos);
                    a6_report(pos, r, ok);
                } else {
                    pos.a6_stone_order(r);
                }
                self.nodes += 1;
                if self.nodes > self.limit {
                    self.put_buf(ply, buf);
                    return false;
                }
                continue;
            }
            // `vleaf`: an answer that captures nothing, its child predicted where it exits at once (threat_vleaf.rs)
            #[cfg(feature = "vleaf")]
            let v = if (k < nf5 || ct) && !pos.captures_at_bb(me, r) {
                let f = &buf.mv[..nf5];
                let wm = match f.first() {
                    Some(&c) if c as usize != r => Some(c as usize),
                    _ => f.get(1).map(|&c| c as usize),
                };
                if wm.is_none() && caps4 { None } else { Some(self.vleaf_child::<R>(pos, r, wm, depth, ply + 1)) }
            } else {
                None
            };
            #[cfg(not(feature = "vleaf"))]
            let v: Option<bool> = None;
            let won = match v {
                Some(w) => w,
                None => {
                    #[cfg(feature = "vleaf-stats")]
                    vleaf::bump(vleaf::C_DEF_MAKE);
                    self.make(pos, r);
                    #[cfg(feature = "vleaf-stats")]
                    let vcap = pos.last_captured() > 0;
                    let w = self.attack_bb::<R>(pos, depth, ply + 1);
                    #[cfg(feature = "vleaf-stats")]
                    vleaf::note_answer(vcap, self.record, self.vexit, pos.captures[opp as usize] == 4);
                    // `zcount`: a reply that wins the child is noted below; read its windows now, while it is made,
                    // instead of a second make / undo there (with `vleaf`, only a capturing reply: a quiet one is
                    // noted without a make anyway)
                    #[cfg(feature = "zcount")]
                    if w && self.record && (pos.last_captured() > 0 || !cfg!(feature = "vleaf")) {
                        self.note_reply_scan_bb(pos, r);
                        kept = true;
                    }
                    self.undo(pos);
                    w
                }
            };
            if !won {
                self.put_buf(ply, buf);
                return false;
            }
            if self.record {
                #[cfg(feature = "zcount")]
                if kept {
                    self.note_reply_kept_checked_bb(pos, r);
                } else {
                    self.note_reply_bb(pos, r);
                }
                #[cfg(not(feature = "zcount"))]
                self.note_reply_bb(pos, r);
                self.zone_def.push(r as u16);
            }
            let sub = &self.bufs[ply + 1].line;
            if !found || sub.len() + 1 > buf.line.len() {
                found = true;
                buf.line.clear();
                buf.line.push(r);
                buf.line.extend_from_slice(sub);
            }
        }
        self.put_buf(ply, buf);
        if self.record {
            self.note_defender_node(pos, opp);
        }
        found
    }
}

/// `zcount`, debug builds: how many zone notes of replies read while made were checked against `note_reply_bb`.
#[cfg(all(feature = "zcount", debug_assertions))]
static ZR_CHECKS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// `zcount`: the count of those checks so far (0 in release builds; tests/fast7.rs).
#[cfg(feature = "zcount")]
pub fn zcount_reply_checks() -> u64 {
    #[cfg(debug_assertions)]
    return ZR_CHECKS.load(std::sync::atomic::Ordering::Relaxed);
    #[cfg(not(debug_assertions))]
    0
}

/// Moves for the defender that act anywhere on the board: its own fours and fives, its captures, and moves that
/// create a capture threat against the attacker.
pub fn global_counters(pos: &Position, def: u8, out: &mut Vec<u16>) {
    let att = 3 - def;
    four_moves(pos, def, out);
    pos.capture_moves(def, out);
    // capture threats: cells x with  x def? no: pattern  D A A x  -> playing ... we need cells that make D A A _ or _ A A D
    let b = &pos.board;
    for i in 0..pos.n_stones {
        let a = pos.stones[i] as usize;
        if b[a] != att {
            continue;
        }
        for d in DIRS8 {
            let a1 = (a as isize + d) as usize;
            if b[a1] != att {
                continue;
            }
            let before = (a as isize - d) as usize;
            let after = (a as isize + 2 * d) as usize;
            // pair (a, a1); a move at one end with the defender on the other end, or the other end empty, makes
            // or prepares a capture threat
            if b[before] == EMPTY && (b[after] == def || b[after] == EMPTY) && !out.contains(&(before as u16)) {
                out.push(before as u16);
            }
            if b[after] == EMPTY && (b[before] == def || b[before] == EMPTY) && !out.contains(&(after as u16)) {
                out.push(after as u16);
            }
        }
    }
}

/// Victory by continuous threats (fours and threes), proof-number flavoured depth-first search with relevance
/// zones. `max_moves` bounds attacker moves.
pub struct Vct {
    pub nodes: u64,
    pub limit: u64,
    /// cells a successful search depended on (with `solve_zone`)
    pub zone: Vec<u16>,
    record: bool,
    vcf: Vcf,
    failed: FailTable,
    pub vcf_depth: i32,
    /// capture threats as threats (one capture from a capture win), here and in the inner VCF (`Vcf`)
    pub capture_threats: bool,
    /// the inner VCF's `capture_opens`
    pub capture_opens: bool,
    /// threat moves tried at an attacker node, best first by move ordering (0: all)
    pub max_threats: usize,
}

/// Default of `Vct::max_threats`.
pub const VCT_THREATS: usize = 12;

/// Printed when threat mode (`--threat`, VCT zones at quiet defender nodes) is on.
pub const VCT_ZONE_WARNING: &str = "warning: --threat uses VCT zones, which lack the VCF zone's capture and flank rules and are not brute-force checked: its proofs are not certified (docs/solving-strategies.md)";

impl Vct {
    pub fn new(limit: u64) -> Vct {
        Vct::with_bits(limit, 10)
    }
    pub fn with_bits(limit: u64, bits: u32) -> Vct {
        Vct {
            nodes: 0,
            limit,
            zone: Vec::new(),
            record: false,
            vcf: Vcf::with_bits(u64::MAX, bits + 2),
            failed: FailTable::new(bits),
            vcf_depth: 8,
            capture_threats: CAPTURE_THREATS,
            capture_opens: CAPTURE_OPENS,
            max_threats: VCT_THREATS,
        }
    }
    /// The same solver with capture threats on or off, and the given threat-move cap (builder style).
    pub fn with_options(mut self, capture_threats: bool, max_threats: usize) -> Vct {
        self.capture_threats = capture_threats;
        self.max_threats = max_threats;
        self
    }

    pub fn solve(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<usize>> {
        self.nodes = 0;
        self.vcf.capture_threats = self.capture_threats;
        self.vcf.capture_opens = self.capture_opens;
        self.attack(pos, max_moves)
    }

    fn quick_vcf(&mut self, pos: &mut Position, zone: bool) -> Option<Vec<usize>> {
        self.vcf.limit = 4000;
        self.vcf.nodes = 0;
        let r = if zone { self.vcf.solve_zone(pos, self.vcf_depth) } else { self.vcf.solve(pos, self.vcf_depth) };
        self.nodes += self.vcf.nodes;
        if zone && r.is_some() {
            let z = self.vcf.zone().clone();
            self.add_zone(&z);
        }
        r
    }

    fn add_zone(&mut self, cells: &[u16]) {
        for &c in cells {
            if !self.zone.contains(&c) {
                self.zone.push(c);
            }
        }
    }

    /// As `solve`, collecting the cells the win depended on: every VCF zone inside it, every threat move with the
    /// empty cells of its lines, and every defender reply. (Threat-space mode of the prover; see prove.rs.)
    pub fn solve_zone(&mut self, pos: &mut Position, max_moves: i32) -> Option<Vec<u16>> {
        self.nodes = 0;
        self.vcf.capture_threats = self.capture_threats;
        self.vcf.capture_opens = self.capture_opens;
        self.zone.clear();
        self.record = true;
        let r = self.attack(pos, max_moves);
        self.record = false;
        r.map(|_| self.zone.clone())
    }

    /// Threat moves for the attacker: fours, and moves making a 3-window that shares an empty cell with another
    /// (an open three or a double), which threaten to make a four that cannot be met. With `capture_threats`
    /// also, one capture from a capture win, the capture threats, and from three captures the captures.
    fn threat_moves(pos: &Position, me: u8, capture_threats: bool) -> Vec<u16> {
        let t = tables();
        let mut out = Vec::with_capacity(32);
        four_moves(pos, me, &mut out);
        if capture_threats && pos.captures[me as usize] >= 3 {
            let mut ex = Vec::new();
            if pos.captures[me as usize] >= 4 {
                capture_threat_moves(pos, me, &mut ex);
            } else {
                pos.capture_moves(me, &mut ex);
            }
            for c in ex {
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        let (cm, co) = (&pos.cnt[me as usize], &pos.cnt[3 - me as usize]);
        for &c in &t.onboard {
            let c = c as usize;
            if pos.board[c] != EMPTY || pos.near[1][c] == 0 || out.contains(&(c as u16)) {
                continue;
            }
            // how many windows through c would hold exactly 3 of mine and none of theirs after playing c
            let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
            let mut n3 = 0;
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                if cm[w] == 2 && co[w] == 0 {
                    n3 += 1;
                }
            }
            if n3 >= 2 {
                out.push(c as u16);
            }
        }
        out
    }

    fn attack(&mut self, pos: &mut Position, depth: i32) -> Option<Vec<usize>> {
        self.nodes += 1;
        if self.nodes > self.limit {
            return None;
        }
        if pos.winner != 0 {
            return None;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if let Some(wm) = pos.winning_move(me) {
            return Some(vec![wm]);
        }
        if pos.n4(opp) > 0 {
            // must answer a four: only replies that also keep the initiative are tried by the VCF below
            return None;
        }
        let rec = self.record;
        if let Some(l) = self.quick_vcf(pos, rec) {
            return Some(l);
        }
        if depth <= 0 {
            return None;
        }
        let key = depth_key(pos.canon_key(), depth);
        if self.failed.contains(key) {
            return None;
        }
        // ties broken by cell, not by the canonical orientation: a stone far away must not change which line
        // is found (proof replay relies on nearby positions giving the same zones)
        let mut ms: Vec<(u16, f64)> = Self::threat_moves(pos, me, self.capture_threats)
            .into_iter()
            .filter(|&c| pos.is_legal(c as usize))
            .map(|c| (c, move_score(pos, c as usize, me) - c as f64 * 1e-6))
            .collect();
        ms.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        if self.max_threats > 0 {
            ms.truncate(self.max_threats);
        }
        for (m, _) in ms {
            let m = m as usize;
            let zl = self.zone.len();
            pos.make(m);
            let r = self.defend(pos, depth - 1);
            pos.undo();
            if let Some(line) = r {
                if self.record {
                    let t = tables();
                    let mut cells = vec![m as u16];
                    let (cm, co) = (&pos.cnt[me as usize], &pos.cnt[opp as usize]);
                    let (a, b) = (t.cw_start[m] as usize, t.cw_start[m + 1] as usize);
                    for &w in &t.cell_wins[a..b] {
                        let w = w as usize;
                        if cm[w] >= 2 && co[w] == 0 {
                            cells.extend(t.win_cells[w].iter().copied());
                        }
                    }
                    self.add_zone(&cells);
                }
                let mut out = vec![m];
                out.extend(line);
                return Some(out);
            }
            if self.record {
                self.zone.truncate(zl);
            }
            if self.nodes > self.limit {
                return None;
            }
        }
        self.failed.insert(key);
        None
    }

    fn defend(&mut self, pos: &mut Position, depth: i32) -> Option<Vec<usize>> {
        if pos.winner != 0 {
            return Some(vec![]);
        }
        let def = pos.to_move;
        let att = 3 - def;
        if pos.winning_move(def).is_some() {
            return None;
        }
        // the threat must be real: after a defender pass, the attacker wins by VCF
        let mut moves: Vec<u16>;
        if has_threat(pos, att, self.capture_threats) {
            // a threat to win at once: its complete answer set (as in `Vcf`)
            moves = Vec::new();
            threat_answers(pos, self.capture_threats, &mut moves);
        } else {
            let key = pos.canon_key();
            let _ = key;
            // null move: flip the side to move
            let mut p2 = pos.clone();
            flip_side(&mut p2);
            self.vcf.limit = 20000;
            self.vcf.nodes = 0;
            let proof = self.vcf.solve_zone(&mut p2, self.vcf_depth);
            self.nodes += self.vcf.nodes;
            proof.as_ref()?;
            moves = self.vcf.zone().clone();
            if self.record {
                let z = moves.clone();
                self.add_zone(&z);
            }
            global_counters(pos, def, &mut moves);
            moves.sort_unstable();
            moves.dedup();
            moves.retain(|&c| pos.board[c as usize] == EMPTY && pos.is_legal(c as usize));
        }
        let mut longest: Option<Vec<usize>> = None;
        for &r in &moves {
            let r = r as usize;
            pos.make(r);
            let line = self.attack(pos, depth);
            pos.undo();
            let line = line?;
            if self.record {
                self.add_zone(&[r as u16]);
            }
            if longest.as_ref().is_none_or(|l| line.len() + 1 > l.len()) {
                let mut l = vec![r];
                l.extend(line);
                longest = Some(l);
            }
            if self.nodes > self.limit {
                return None;
            }
        }
        longest
    }
}

/// Gives the move to the other side without placing a stone (keys updated), for null-move threat tests.
pub fn flip_side(pos: &mut Position) {
    pos.to_move = 3 - pos.to_move;
    let z = tables().zside;
    for k in pos.keys.iter_mut() {
        *k ^= z;
    }
}
