//! Proof transfer by relevance zones: a proof found in a template position also proves a position that differs
//! from it only by defender stones the proof cannot see.
//!
//! **The zone of a proof.** Take a proven attacker-to-move position P whose proof T is *tactical*: every defender
//! node of T is forced (the attacker has a four) or a zone node (the attacker wins by continuous fours after a
//! defender pass), none is a quiet full-width node. `Dfpn::proof_zone` reads T back from the table and computes
//! its zone, two sets of cells:
//! * `att`: where T may place an attacker stone: its attacker moves and immediate wins, and the attacker moves of
//!   every continuous-four (VCF) win it relies on, over the whole VCF tree (`Vcf::zone_att`): the leaves' wins,
//!   and at each zone node the win V that lets the solver drop the defender moves outside its list;
//! * `def`: the other cells of T's defender move lists and of those wins' replies (`Vcf::zone_def`), where T may
//!   place a defender stone.
//!
//! (A VCF zone's other cells, its windows, flanks and four completions, make the zone lemma hold in P; the lemma
//! below needs only the cells that are played. A zone node whose win, found again, is not covered by its list
//! gives no zone.)
//!
//! **The shadow** of a cell f is f and every cell on the four lines through f within distance 4: every cell of
//! every five-window through f and of every four-cell capture pattern through f.
//!
//! **Transfer lemma.** Let Q be P plus defender stones on a set F of cells empty in P, with the same side to move
//! and the same capture counts. Suppose that for every f in F
//! * (a) no cell of shadow(f) is in `att`, and f is not in `def`;
//! * (b) Q has no attacker pair next to f on a line (f+d and f+2d both attacker stones, any of 8 directions d);
//! * (c) every five-window through f holds at most one cell, other than f, that is a defender stone of Q or in
//!   `def`.
//!
//! Then the attacker wins Q. (The *strict* condition, `transfers`: no other stone of Q in shadow(f) and no zone
//! cell at all in it. It implies (a) to (c).)
//!
//! *Proof.* The attacker plays T in Q. Attacker stones are only ever placed on `att` cells, so by (a) none is ever
//! placed in a shadow. Defender stones are placed in shadow(f) only on `def` cells (T's lists), by the one move m
//! with which the defender leaves T's lists at a zone node (play then follows V, all on `att` cells) and by a move
//! that loses at once. So by (c) a five-window through f never holds more than 3 defender stones before that last
//! move, and 4 after it: an F stone never takes part in a defender four or five. A capture involving f needs an
//! attacker stone moving into shadow(f) (f captured) or an attacker pair next to f (f as the far end of a defender
//! capture): neither by (a) and (b). So every move has the same fives, fours and captures as in the same line
//! without F, and T's own fives and fours never use a window through f (f is never an attacker stone there, (a)).
//! By induction over T:
//! * an attacker move of T is on `att`, empty in Q; immediate wins stay wins;
//! * at a forced node, a defender move outside T's list (the five cells and captures) neither blocks nor captures
//!   nor wins (it would win without F too, and then the node would not be proven), and the attacker makes five;
//! * at a zone node, a defender move m outside T's list is outside V's zone and the global counters, so V wins
//!   after it without F (the zone lemma every strict-mode proof relies on, `tests/zone_capture.rs`), all of V on
//!   `att`; with F it plays out the same, since F changes no five, four or capture;
//! * a defender move in T's list leads to T's child plus F; a continuous-four leaf plays out the same.
//!
//! F's cells are occupied in Q, which only takes moves from the defender; T never plays on them ((a): f is not in
//! `att` or `def`).
//!
//! The conditions are checked on the boards alone, so the lemma needs no assumption about how Q was reached. A
//! position proven by transfer gets the template's zone with F added to `att`: Q plus defender stones F' that
//! satisfy the conditions for Q is P plus F and F', which satisfies them for P (no f' has an f in its shadow, so no
//! window through an f gains a stone, and `att` and `def` only grew).
//!
//! The proof argues from continuous *fours*: every attacker move of a VCF tree it relies on is a four or a win,
//! and every forced node is forced by an attacker four. The VCF counts capture threats as forcing moves (on by
//! default, `Vcf::capture_threats`), and df-pn forces a node where the attacker is one capture from a capture win
//! (`Dfpn::capture_win_threat`); neither is covered by the proof above (attacker captures removing defender
//! stones, a fifth capture on a `def` cell as the win). So a zone walk gives no zone (`ZFail::NoZone`, counted in
//! `DfpnStats::zone_capture`) when a VCF it reads uses a capture threat or a capture as an attacker move
//! (`Vcf::last_ct` > 0) or a defender node is forced by a capture win rather than a four. With
//! `--no-capture-threats` neither ever happens and the walks are the fours-only ones. Extending the lemma needs
//! the proof redone and `tests/zone_transfer.rs` rerun with capture threats in the zones.
//!
//! **Bookkeeping.** A position proven by transfer is stored as `TRANSFERRED`: proven, with the template's first
//! move, no tree of its own. Its zone lives only in `Dfpn::tzones` (the template's walked zone, shared, plus the
//! extra stones); replays and zone walks never walk below such an entry. Walked zones are memoized per node in
//! `Dfpn::zones`: a found zone and "no zone" (a quiet node) for good, a node with no proven entry (`Missing`:
//! not proven yet, evicted, or a regenerated list that differs) only for `ZONE_RETRY` MID calls. Zone walks read
//! cached move lists but do not fill the move cache.
//!
//! `tests/zone_transfer.rs` checks the lemma on random positions with a zone-free checker, and the transfers
//! df-pn makes in its own searches.
//!
//! **Quiet nodes (RZS, an exploration mode: `ProveOpts::rzs`, off by default; not checked by the long tests).**
//! Without it a walk that meets a quiet full-width defender node X gives no zone. With it (the relevance-zone
//! rule of Shih, Wu, Wei and Wu, AAAI 2022, tightened for Pente), X's zone is
//! * the zone Zp of the proof of X's pass position (the defender skips its move), plus
//! * for every reply m the transfer conditions do not let Zp's proof cover (X + m is X's pass position plus the
//!   defender stone m: m *outside* Zp means (a) to (c) hold for F = {m} and m captures nothing), the cell m (in
//!   `def`) and the zone of the proof of X + m.
//!
//! An outside reply acts like a pass: Zp's proof wins X + m by the lemma, so it adds nothing. It is a *free*
//! defender stone, though, and the lemma's window count (c) allows one other stone per window, so free stones
//! are counted: `Zone::q` is the most quiet layers met on one line of the proof (X's is 1 + Zp's, and at least
//! that of every walked reply). Only q <= 1 is accepted: a walk whose quiet node's pass proof has a quiet layer
//! of its own gives no zone (`NZ_LAYERS`), and a transfer from a proof with q = 1 needs every extra stone f
//! *alone* in each five-cell window through it (no other defender stone, no `def` cell: (c) with 0 for 1).
//! Then a window through an extra stone f holds at most f and the one free stone m, and m's own windows hold at
//! most f besides what the walk counted, since f's windows hold no `def` cell. Capture flanks need no extra
//! cells: a pair the proof makes or threatens lies within 2 of its flanks on a line, so in the flank's shadow.
//! The argument is a sketch for exploration runs; the long brute-force checks of the lemma have not run with it.

use super::*;
use std::sync::{Arc, OnceLock};

/// A set of cells (bit c: cell c).
pub type Cells = [u64; 10];
const _: () = assert!(SIZE <= 640);
pub const NO_CELLS: Cells = [0; 10];

#[inline]
pub fn cells_set(z: &mut Cells, c: usize) {
    z[c >> 6] |= 1 << (c & 63);
}
#[inline]
pub fn cells_has(z: &Cells, c: usize) -> bool {
    (z[c >> 6] >> (c & 63)) & 1 != 0
}
#[inline]
fn cells_or(a: &mut Cells, b: &Cells) {
    for i in 0..10 {
        a[i] |= b[i];
    }
}
#[inline]
fn cells_meet(a: &Cells, b: &Cells) -> bool {
    (0..10).any(|i| a[i] & b[i] != 0)
}
pub fn cells_count(z: &Cells) -> u32 {
    z.iter().map(|w| w.count_ones()).sum()
}

/// The zone of a proof (module docs): cells where it may place attacker stones, and the other cells of its
/// defender move lists.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Zone {
    pub att: Cells,
    pub def: Cells,
    /// quiet layers (RZS, module docs): the most quiet nodes on one line of the proof whose outside replies are
    /// covered by their pass proof (0: a tactical proof)
    pub q: u8,
    /// survey only (`ProveOpts::rzs_survey`): 1 if a node of the proof needed capture threats or captures (its
    /// cells taken as they are played; no zone outside the survey)
    pub ct: u8,
}

impl Zone {
    pub fn all(&self) -> Cells {
        let mut z = self.att;
        cells_or(&mut z, &self.def);
        z
    }
    fn union(&mut self, o: &Zone) {
        cells_or(&mut self.att, &o.att);
        cells_or(&mut self.def, &o.def);
        self.q = self.q.max(o.q);
        self.ct = self.ct.max(o.ct);
    }
    /// `def` without the `att` cells
    fn normalize(&mut self) {
        for i in 0..10 {
            self.def[i] &= !self.att[i];
        }
    }
    pub fn size(&self) -> u32 {
        cells_count(&self.all())
    }
}

/// shadow(c): c and every on-board cell on one of the four lines through c within distance 4.
pub fn shadow(c: usize) -> &'static Cells {
    static S: OnceLock<Vec<Cells>> = OnceLock::new();
    &S.get_or_init(|| {
        let t = tables();
        let mut v = vec![NO_CELLS; SIZE];
        for &c in &t.onboard {
            let c = c as usize;
            let (x, y) = (col_of(c), row_of(c));
            for (dx, dy) in [(1, 0), (0, 1), (1, 1), (1, -1)] {
                for k in -4..=4i32 {
                    let (xx, yy) = (x + k * dx, y + k * dy);
                    if xx >= 0 && yy >= 0 && xx < N as i32 && yy < N as i32 {
                        cells_set(&mut v[c], idx(xx as usize, yy as usize));
                    }
                }
            }
        }
        v
    })[c]
}

/// The cells where `pr` has a defender stone and `pt` is empty, when that is the only difference between the two
/// boards and both have the same side to move, the same capture counts and no winner. None otherwise (or more
/// than 8 such stones).
pub fn extra_defender_stones(pr: &Position, pt: &Position, def: u8) -> Option<Vec<usize>> {
    if pr.to_move != pt.to_move || pr.captures != pt.captures || pr.winner != 0 || pt.winner != 0 || pr.tournament != pt.tournament {
        return None;
    }
    // the tournament rule makes legality depend on the move number early on
    if pr.tournament && pt.move_count.min(pr.move_count) < 4 {
        return None;
    }
    for i in 0..pt.n_stones {
        let s = pt.stones[i] as usize;
        if pr.board[s] != pt.board[s] {
            return None;
        }
    }
    let mut f = Vec::new();
    for i in 0..pr.n_stones {
        let s = pr.stones[i] as usize;
        if pt.board[s] != pr.board[s] {
            if pt.board[s] != EMPTY || pr.board[s] != def || f.len() >= 8 {
                return None;
            }
            f.push(s);
        }
    }
    Some(f)
}

/// Whether no cell of shadow(f) other than f holds a stone of `pr`, for every f in `f`.
pub fn isolated(pr: &Position, f: &[usize]) -> bool {
    let mut stones = NO_CELLS;
    for i in 0..pr.n_stones {
        cells_set(&mut stones, pr.stones[i] as usize);
    }
    f.iter().all(|&c| {
        let s = shadow(c);
        (0..10).all(|i| {
            let own = if i == c >> 6 { 1u64 << (c & 63) } else { 0 };
            s[i] & stones[i] & !own == 0
        })
    })
}

/// The strict condition: every f isolated, and no shadow meets the zone at all (a zone with more than one quiet
/// layer transfers nothing).
pub fn strict_ok(pr: &Position, f: &[usize], zone: &Zone) -> bool {
    let all = zone.all();
    zone.q <= 1 && isolated(pr, f) && f.iter().all(|&c| !cells_meet(shadow(c), &all))
}

/// The lemma's conditions (a) to (c) (module docs) for extra defender stones `f` of `q`; for a zone with one
/// quiet layer (RZS), (c) with no other cell at all in f's windows; none for more layers.
pub fn relaxed_ok(q: &Position, f: &[usize], zone: &Zone) -> bool {
    if zone.q > 1 {
        return false;
    }
    let tol = if zone.q == 0 { 1 } else { 0 };
    let t = tables();
    let def = q.board[f[0]];
    let att = 3 - def;
    f.iter().all(|&c| {
        if cells_meet(shadow(c), &zone.att) || cells_has(&zone.def, c) {
            return false;
        }
        for d in DIRS8 {
            let (c1, c2) = ((c as isize + d) as usize, (c as isize + 2 * d) as usize);
            if q.board[c1] == att && q.board[c2] == att {
                return false;
            }
        }
        let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        t.cell_wins[a..b].iter().all(|&w| {
            t.win_cells[w as usize].iter().filter(|&&x| x as usize != c && (q.board[x as usize] == def || cells_has(&zone.def, x as usize))).count() <= tol
        })
    })
}

/// RZS: whether reply `m`, just played by the defender in `q` (X + m, `caps` X's capture counts), is outside
/// zone `zp` of X's pass proof: it captured nothing and (a) to (c) hold for F = {m} (with `zp`'s own layers).
pub fn outside(q: &Position, m: usize, caps: [u8; 3], zp: &Zone) -> bool {
    q.winner == 0 && q.captures == caps && relaxed_ok(q, &[m], zp)
}

/// Why a zone walk gave no zone (`Dfpn::zfail_why`, `Walked::NoZone`): another reason (a defender win, a stored
/// move that does not fit, a continuous-four leaf not found again, a `LOADED` proof), a quiet full-width node
/// (RZS off), a capture threat or capture win, a zone node whose list does not hold its win, a quiet node whose
/// pass position is not proven, a quiet node whose pass proof has a quiet layer of its own (RZS), a proof too
/// large for the walk's budget.
pub const NZ_OTHER: u8 = 0;
pub const NZ_QUIET: u8 = 1;
pub const NZ_CAPTURE: u8 = 2;
pub const NZ_UNCOVERED: u8 = 3;
pub const NZ_NOPASS: u8 = 4;
pub const NZ_LAYERS: u8 = 5;
pub const NZ_LARGE: u8 = 6;

/// Kinds of pass proofs (`DfpnStats::rzs_kind`): a zone with no quiet layer (tactical), with one (RZS), no zone
/// by `NZ_*` (2 + reason), a node with no proven entry, the search's budget.
pub const NKIND: usize = 12;
pub const RZS_KINDS: [&str; NKIND] =
    ["tactical", "quiet (1 layer)", "no zone: other", "no zone: quiet node", "no zone: capture threat", "no zone: zone node not covering its win", "no zone: quiet node without a pass proof", "no zone: 2+ quiet layers", "no zone: too large", "missing entry", "search budget", "survey: 2+ quiet layers"];
pub const KIND_MISSING: usize = 9;

/// Why a zone walk met a missing entry (`Dfpn::zmiss_why`): an attacker node with no proof in the table, one
/// proven by transfer whose zone is not in this search's memo (the memo is per search, so per tree worker), a
/// quiet node (RZS) whose pass position has no decided entry.
pub const MISS_ABSENT: u8 = 0;
pub const MISS_TRANSFERRED: u8 = 1;
pub const MISS_NOPASS: u8 = 2;
pub const NMISS: usize = 3;
pub const MISS_KINDS: [&str; NMISS] = ["attacker node not in the table", "proven by transfer, zone not in this search's memo", "quiet node's pass position undecided"];
pub const KIND_BUDGET: usize = 10;
pub const KIND_LAYERS2: usize = 11;

/// A reply's distance class (to the nearest stone of `p`, before the reply): 1-2, 3-4, 5-6, 7 or more.
pub fn dist_class(p: &Position, m: usize) -> usize {
    let d = (0..p.n_stones).map(|i| cheb(p.stones[i] as usize, m)).min().unwrap_or(99);
    match d {
        ..=2 => 0,
        3..=4 => 1,
        5..=6 => 2,
        _ => 3,
    }
}

/// Whether `pr` transfers from template `pt` with proof zone `zone` (`relaxed`: conditions (a) to (c), else the
/// strict condition).
pub fn transfers(pr: &Position, pt: &Position, def: u8, zone: &Zone, relaxed: bool) -> bool {
    match extra_defender_stones(pr, pt, def) {
        Some(f) if !f.is_empty() => {
            if relaxed {
                relaxed_ok(pr, &f, zone)
            } else {
                strict_ok(pr, &f, zone)
            }
        }
        _ => false,
    }
}

/// Where a transfer was tried: at the pass stage, for a reply; at an attacker node of a walking replay; at a
/// defender node of a replay whose template node has a proven pass, for a reply.
pub const SITE_PASS: u8 = 0;
pub const SITE_REPLAY_ATT: u8 = 1;
pub const SITE_REPLAY_DEF: u8 = 2;

/// What `Dfpn::try_transfer` found: no proof; the position was proven already (no transfer made, none counted);
/// a transfer made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transfer {
    No,
    Known,
    Made,
}

/// One transfer a search made (tests).
pub struct LoggedTransfer {
    pub real: Box<Position>,
    pub template: Box<Position>,
    /// `SITE_PASS`, `SITE_REPLAY_ATT` or `SITE_REPLAY_DEF`
    pub site: u8,
    /// extra defender stones
    pub stones: usize,
    /// the template was itself proven by transfer
    pub chained: bool,
    /// quiet layers of the template's zone (`Zone::q`; 1 only with RZS)
    pub layers: u8,
}

/// Tests: the transfers a search made, up to `max_pairs` of each class (`TransferLog::class`: site, one or more
/// stones, chained or not). A position proven by transfer is stored as `TRANSFERRED`, with the template's first
/// move but without the rest of its tree; `sources` maps it (by `keys[0]`) to its template, so a checker can
/// follow the template's tree instead.
#[derive(Default)]
pub struct TransferLog {
    pub pairs: Vec<LoggedTransfer>,
    /// transfers made, and pairs kept, by class
    pub made: [u64; 12],
    pub kept: [usize; 12],
    pub max_pairs: usize,
    pub sources: std::collections::HashMap<u64, Box<Position>>,
    pub max_sources: usize,
}

impl TransferLog {
    pub fn class(site: u8, stones: usize, chained: bool) -> usize {
        site as usize * 4 + (stones > 1) as usize * 2 + chained as usize
    }
}

/// Why a zone walk gave no zone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum ZFail {
    /// the proof has a quiet full-width defender node (or a tree that does not fit its position): no zone for good
    NoZone,
    /// a node of the proof has no proven entry: not proven yet, evicted, a regenerated list that differs from the
    /// one searched, or a position proven by transfer whose zone the memo no longer holds
    Missing,
    /// the walk ran out of its budget (or the search's)
    Budget,
}

/// A memoized zone walk of one position (`Dfpn::zones`).
#[derive(Clone)]
pub enum Walked {
    Zone(Arc<Zone>),
    /// no zone for good: a quiet node in the proof, or a proof too large for `zone_budget` (why: `NZ_*`)
    NoZone(u8),
    /// `ZFail::Missing`: no zone until the search has made this many MID calls, then walked again (why:
    /// `MISS_KINDS`)
    Missing(u64, u8),
}

/// A zone as the memo holds it: a walked zone plus extra attacker cells, the extra stones of the transfers that
/// lead to it (module docs), so every position proven from one template shares the template's zone.
#[derive(Clone)]
pub struct ZoneRef {
    base: Arc<Zone>,
    extra: [u16; 8],
    n: u8,
}

impl ZoneRef {
    fn walked(z: Arc<Zone>) -> ZoneRef {
        ZoneRef { base: z, extra: [0; 8], n: 0 }
    }
    pub fn zone(&self) -> Zone {
        let mut z = *self.base;
        for &c in &self.extra[..self.n as usize] {
            cells_set(&mut z.att, c as usize);
        }
        z.normalize();
        z
    }
    /// this zone with the cells `f` added to `att`
    fn with(&self, f: &[usize]) -> ZoneRef {
        let n = self.n as usize;
        if n + f.len() <= self.extra.len() {
            let mut r = self.clone();
            for (i, &c) in f.iter().enumerate() {
                r.extra[n + i] = c as u16;
            }
            r.n = (n + f.len()) as u8;
            r
        } else {
            let mut z = self.zone();
            for &c in f {
                cells_set(&mut z.att, c);
            }
            z.normalize();
            ZoneRef::walked(Arc::new(z))
        }
    }
}

/// MID calls before a walk that met a missing entry is tried again
pub const ZONE_RETRY: u64 = 4096;
/// memo sizes (each is cleared on its own when full): walked nodes, positions proven by transfer
const ZONES_MAX: usize = 1 << 15;
const TZONES_MAX: usize = 1 << 17;

impl<'a> Dfpn<'a> {
    /// The zone of the table's proof of `p` (attacker to move, proven), memoized per position as it stands. None:
    /// no tactical proof in the table, or the walk needed more than `zone_budget` steps (each counts as a MID call).
    pub fn proof_zone(&mut self, p: &mut Position, depth: usize) -> Option<ZoneRef> {
        let key = p.keys[0];
        if let Some(z) = self.tzone(key) {
            self.stats.zone_memo += 1;
            return Some(z);
        }
        match self.zones.get(&key) {
            Some(Walked::Zone(z)) => {
                self.stats.zone_memo += 1;
                return Some(ZoneRef::walked(z.clone()));
            }
            Some(Walked::NoZone(w)) => {
                self.zfail_why = *w;
                self.stats.zone_memo += 1;
                return None;
            }
            Some(Walked::Missing(t, w)) if self.stats.mid_calls < *t => {
                self.zfail_why = 99;
                self.zmiss_why = *w;
                self.stats.zone_memo += 1;
                return None;
            }
            _ => {}
        }
        self.stats.zone_walks += 1;
        let mut budget = self.o.zone_budget;
        self.zfail_why = NZ_OTHER;
        match self.zone_walk(p, depth, &mut budget) {
            Ok(z) => {
                self.stats.zone_found += 1;
                self.stats.zone_cells += z.size() as u64;
                let a = match self.zones.get(&key) {
                    Some(Walked::Zone(a)) => a.clone(),
                    _ => Arc::new(z),
                };
                Some(ZoneRef::walked(a))
            }
            Err(e) => {
                if e == ZFail::Missing {
                    self.stats.zone_missing += 1;
                    self.zfail_why = 99;
                }
                // a walk out of the search's own budget is not remembered; a too-large proof is
                if e == ZFail::Budget {
                    self.zfail_why = if budget < 0 { NZ_LARGE } else { 98 };
                    if budget < 0 {
                        self.zone_put(key, Walked::NoZone(NZ_LARGE));
                    }
                }
                None
            }
        }
    }

    /// RZS kind of the proof of pass template `pt` (`RZS_KINDS`), and its zone if it has one.
    pub(super) fn rzs_classify(&mut self, pt: &mut Position, depth: usize) -> (usize, Option<Zone>) {
        match self.proof_zone(pt, depth) {
            Some(zr) => {
                let z = zr.zone();
                let k = if z.q >= 2 { KIND_LAYERS2 } else { (z.q > 0) as usize };
                (k, Some(z))
            }
            None => {
                let k = self.zfail_kind();
                if k == KIND_MISSING {
                    self.stats.rzs_miss_kind[self.zmiss_why as usize] += 1;
                }
                (k, None)
            }
        }
    }

    /// The zone of position `key` proven by transfer: this search's memo, then (RZS) the table's shared one.
    fn tzone(&mut self, key: u64) -> Option<ZoneRef> {
        if let Some(z) = self.tzones.get(&key) {
            return Some(z.clone());
        }
        if self.o.rzs == 0 {
            return None;
        }
        let z = self.tt.table.tzones.lock().unwrap().get(&key).cloned()?;
        self.stats.rzs_shared_hits += 1;
        if self.tzones.len() >= TZONES_MAX {
            self.tzones.clear();
        }
        self.tzones.insert(key, z.clone());
        Some(z)
    }

    /// A walk step met a missing entry at `p` for `why` (`MISS_KINDS`): recorded for the RZS diagnostics.
    fn missing(&mut self, p: &Position, why: u8) -> Result<Zone, ZFail> {
        self.zmiss_why = why;
        if self.o.rzs > 0 {
            self.stats.rzs_miss[why as usize] += 1;
            self.zmiss_at = p.moves().iter().map(|&c| c as u16).collect();
        }
        Err(ZFail::Missing)
    }

    /// The `RZS_KINDS` index of why the last `proof_zone` gave no zone.
    fn zfail_kind(&self) -> usize {
        match self.zfail_why {
            99 => KIND_MISSING,
            98 => KIND_BUDGET,
            w => 2 + (w as usize).min(KIND_MISSING - 3),
        }
    }

    /// RZS census and the tree's reply stage: the kind of the proof of `pass` (the AND position `pos` with the
    /// defender to move, flipped; proven) and, for each of `replies`, whether its zone covers it (`outside`).
    /// The walk's steps are not counted as MID calls when `free` (a census must not change the search).
    pub fn rzs_cover(&mut self, pos: &mut Position, pass: &mut Position, replies: &[u16], free: bool) -> (usize, Option<Zone>, Vec<bool>) {
        let (c0, s0) = (self.stats.mid_calls, self.stats.zone_steps);
        let (kind, z) = self.rzs_classify(pass, 1);
        if free {
            self.stats.rzs_walk_steps += self.stats.zone_steps - s0;
            self.stats.mid_calls = c0;
        }
        let mut cov = vec![false; replies.len()];
        let zq = z.map(|mut z| {
            z.q = z.q.min(1);
            z
        });
        if let Some(z) = &zq {
            let caps = pos.captures;
            for (k, &m) in replies.iter().enumerate() {
                if pos.board[m as usize] != EMPTY {
                    continue;
                }
                pos.make(m as usize);
                cov[k] = outside(pos, m as usize, caps, z);
                pos.undo();
            }
        }
        (kind, z, cov)
    }

    /// Proof transfer of the pass proof of `pt` to `pr` (`pt` plus the reply just played), as at df-pn's pass
    /// stage (`SITE_PASS`); true when `pr` is proven by it or was proven already.
    pub fn pass_transfer(&mut self, pr: &mut Position, pt: &mut Position) -> bool {
        let t = self.try_transfer(pr, pt, 1, SITE_PASS);
        if t == Transfer::Made {
            self.stats.pass_transfers += 1;
        }
        t != Transfer::No
    }

    fn zone_put(&mut self, key: u64, w: Walked) {
        if self.zones.len() >= ZONES_MAX {
            self.zones.clear();
        }
        self.zones.insert(key, w);
    }

    /// The defender's moves at a zone-walk node as the search generates them, without the search's side effects:
    /// a cached list tells `terminal` the node was found not terminal before (which the walk never checked), and
    /// the node counters count searched nodes.
    fn walk_moves(&mut self, p: &mut Position, depth: usize) -> (Vec<(u16, u32)>, bool) {
        if self.use_mcache && depth != self.root_depth {
            if let Some((ms, full)) = self.mcache.get(&self.mc_key(p)) {
                return (ms.clone(), *full);
            }
        }
        let s = &self.stats;
        let saved = (s.full_width, s.zone_nodes, s.forced_nodes, s.capture_forced, s.zone_ct);
        let r = self.gen_moves_raw(p, depth);
        let s = &mut self.stats;
        (s.full_width, s.zone_nodes, s.forced_nodes, s.capture_forced, s.zone_ct) = saved;
        r
    }

    fn zone_walk(&mut self, p: &mut Position, depth: usize, budget: &mut i64) -> Result<Zone, ZFail> {
        *budget -= 1;
        self.stats.mid_calls += 1;
        self.stats.zone_steps += 1;
        if *budget < 0 || self.out_of_budget() {
            return Err(ZFail::Budget);
        }
        let att = self.attacker;
        if p.winner != 0 {
            self.zfail_why = NZ_OTHER;
            return if p.winner == att { Ok(Zone::default()) } else { Err(ZFail::NoZone) };
        }
        let key = p.keys[0];
        if let Some(z) = self.tzone(key) {
            return Ok(z.zone());
        }
        match self.zones.get(&key) {
            Some(Walked::Zone(z)) => return Ok(**z),
            Some(Walked::NoZone(w)) => {
                self.zfail_why = *w;
                return Err(ZFail::NoZone);
            }
            Some(Walked::Missing(t, w)) if self.stats.mid_calls < *t => {
                let w = *w;
                if self.o.rzs > 0 {
                    // the node where a memoized missing entry was met (its cause as first met below it)
                    self.zmiss_at = p.moves().iter().map(|&c| c as u16).collect();
                }
                self.zmiss_why = w;
                return Err(ZFail::Missing);
            }
            _ => {}
        }
        self.zfail_why = NZ_OTHER;
        let r = if p.to_move == att {
            if let Some(w) = p.winning_move(att) {
                let mut z = Zone::default();
                cells_set(&mut z.att, w);
                return Ok(z);
            }
            match self.tt.get(p.tkey()).filter(|e| e.pn == 0) {
                None => self.missing(p, MISS_ABSENT),
                // reloaded from disk: no tree, for good
                Some(e) if e.width == LOADED => Err(ZFail::NoZone),
                // proven by transfer, its zone no longer in the memo
                Some(e) if e.width == TRANSFERRED => self.missing(p, MISS_TRANSFERRED),
                Some(e) => {
                    let b = actual_move(p, e.best);
                    if b == NOMOVE {
                        // proven without a tree: a continuous-four win; the cells its tree plays. One that needs
                        // capture threats or captures as attacker moves gives no zone (module docs: the lemma is
                        // proven for fours-only trees)
                        self.vcf.limit = self.o.probe_nodes;
                        let found = self.vcf.solve_zone(p, self.o.vcf_depth).is_some();
                        if found && self.vcf.last_ct > 0 && !self.o.rzs_survey {
                            self.stats.zone_capture += 1;
                            self.zfail_why = NZ_CAPTURE;
                            Err(ZFail::NoZone)
                        } else if found {
                            let mut z = Zone::default();
                            z.ct = (self.vcf.last_ct > 0) as u8;
                            for &c in &self.vcf.zone_att {
                                cells_set(&mut z.att, c as usize);
                            }
                            for &c in &self.vcf.zone_def {
                                cells_set(&mut z.def, c as usize);
                            }
                            z.normalize();
                            Ok(z)
                        } else {
                            Err(ZFail::NoZone)
                        }
                    } else if p.board[b as usize] != EMPTY || !p.is_legal(b as usize) {
                        Err(ZFail::NoZone)
                    } else {
                        p.make(b as usize);
                        let r = self.zone_walk(p, depth + 1, budget);
                        p.undo();
                        r.map(|mut z| {
                            cells_set(&mut z.att, b as usize);
                            z.normalize();
                            z
                        })
                    }
                }
            }
        } else if p.winning_move(p.to_move).is_some() {
            Err(ZFail::NoZone)
        } else {
            // the defender's moves as the search generates them; a quiet full-width node has no zone
            let (ms0, full) = self.walk_moves(p, depth);
            // a position with a symmetry lists one move per class of equivalent moves; Q need not have that
            // symmetry, so the zone takes every move of each class (the table holds them by canonical keys)
            let stab = p.stabilizer();
            let mut ms: Vec<(u16, u32)> = Vec::with_capacity(ms0.len() * stab.len());
            for &(m, w) in &ms0 {
                for &sy in &stab {
                    let c = tables().sym[sy][m as usize];
                    if !ms.iter().any(|x| x.0 == c) {
                        ms.push((c, w));
                    }
                }
            }
            if full && !ms.is_empty() && !self.o.threat_mode && self.o.rzs > 0 {
                // RZS (module docs, "Quiet nodes"): the pass proof's zone plus the replies it can see
                self.rzs_walk(p, depth, budget, &ms)
            } else if full || ms.is_empty() || self.o.threat_mode {
                self.zfail_why = if full { NZ_QUIET } else { NZ_OTHER };
                Err(ZFail::NoZone)
            } else if p.n4(att) == 0 && !self.o.rzs_survey && self.capture_win_threat(p, att) {
                // forced by a capture win (the list is `threat_answers`: the attacker's capture cells too), not by
                // a four: outside the lemma (module docs)
                self.stats.zone_capture += 1;
                self.zfail_why = NZ_CAPTURE;
                Err(ZFail::NoZone)
            } else {
                let mut z = Zone::default();
                // survey: a node forced by a capture win is walked as a forced one (its list, then every reply)
                let cwin = self.o.rzs_survey && p.n4(att) == 0 && self.capture_win_threat(p, att);
                z.ct = cwin as u8;
                let mut res = if p.n4(att) > 0 || cwin {
                    // forced: the list is the five cells and the defender's captures
                    for &(m, _) in &ms {
                        cells_set(&mut z.def, m as usize);
                    }
                    Ok(())
                } else {
                    // a zone node: the list is a VCF win's zone after a pass plus the global counters. That win,
                    // found again here, accounts for the moves outside the list if the list holds all of its
                    // zone's empty cells: its attacker moves go to `att`, its replies and the list to `def`.
                    // Otherwise there is no zone: the cells the move generator's own win plays are not known
                    // (the list holds its empty cells, but not the cells its captures free and it plays again)
                    flip_side(p);
                    self.vcf.limit = self.o.probe_nodes;
                    let found = self.vcf.solve_zone(p, self.o.vcf_depth).is_some();
                    flip_side(p);
                    // a win with capture threats or captures as attacker moves is outside the lemma (module docs)
                    let ct = found && self.vcf.last_ct > 0;
                    let covered = found
                        && (!ct || self.o.rzs_survey)
                        && self.vcf.zone().iter().all(|&c| {
                            let c = c as usize;
                            p.board[c] != EMPTY || !p.is_legal(c) || ms.iter().any(|x| x.0 as usize == c)
                        });
                    if covered {
                        z.ct = z.ct.max(ct as u8);
                        for &(m, _) in &ms {
                            cells_set(&mut z.def, m as usize);
                        }
                        for &c in &self.vcf.zone_att {
                            cells_set(&mut z.att, c as usize);
                        }
                        for &c in &self.vcf.zone_def {
                            cells_set(&mut z.def, c as usize);
                        }
                        Ok(())
                    } else {
                        if ct {
                            self.stats.zone_capture += 1;
                            self.zfail_why = NZ_CAPTURE;
                        } else {
                            self.stats.zone_uncovered += 1;
                            self.zfail_why = NZ_UNCOVERED;
                        }
                        Err(ZFail::NoZone)
                    }
                };
                for &(m, _) in &ms {
                    if res.is_err() {
                        break;
                    }
                    p.make(m as usize);
                    let r = self.zone_walk(p, depth + 1, budget);
                    p.undo();
                    match r {
                        Ok(zc) => z.union(&zc),
                        Err(e) => res = Err(e),
                    }
                }
                res.map(|_| {
                    z.normalize();
                    z
                })
            }
        };
        // complete walks are kept; a missing entry is kept for a while (it may be proven later); budget failures
        // are not (the node may fit a later walk)
        match r {
            Ok(z) => self.zone_put(key, Walked::Zone(Arc::new(z))),
            Err(ZFail::NoZone) => self.zone_put(key, Walked::NoZone(self.zfail_why)),
            Err(ZFail::Missing) => self.zone_put(key, Walked::Missing(self.stats.mid_calls + ZONE_RETRY, self.zmiss_why)),
            Err(ZFail::Budget) => {}
        }
        r
    }

    /// RZS at a quiet full-width defender node `p` of a proof (module docs, "Quiet nodes"), its replies `ms` (every
    /// member of each class): the zone of its pass proof, plus each reply that zone cannot cover with its own
    /// zone. The pass proof must have no quiet layer of its own (the node then has one).
    fn rzs_walk(&mut self, p: &mut Position, depth: usize, budget: &mut i64, ms: &[(u16, u32)]) -> Result<Zone, ZFail> {
        flip_side(p);
        let pass = self.tt.get(p.tkey());
        let zp = match pass {
            Some(e) if e.pn == 0 => self.zone_walk(p, depth + 1, budget),
            Some(e) if e.dn == 0 => {
                self.zfail_why = NZ_NOPASS;
                Err(ZFail::NoZone)
            }
            _ => self.missing(p, MISS_NOPASS),
        };
        flip_side(p);
        let zp = zp?;
        if zp.q > 0 && !self.o.rzs_survey {
            self.zfail_why = NZ_LAYERS;
            return Err(ZFail::NoZone);
        }
        let mut z = zp;
        z.q = zp.q.saturating_add(1);
        let caps = p.captures;
        let (mut out, mut inside) = (0u64, 0u64);
        for &(m, _) in ms {
            let m = m as usize;
            if p.board[m] != EMPTY || !p.is_legal(m) {
                continue;
            }
            p.make(m);
            if outside(p, m, caps, &zp) {
                p.undo();
                out += 1;
                continue;
            }
            inside += 1;
            let r = self.zone_walk(p, depth + 1, budget);
            p.undo();
            let zc = r?;
            if zc.q > 1 && !self.o.rzs_survey {
                self.zfail_why = NZ_LAYERS;
                return Err(ZFail::NoZone);
            }
            z.union(&zc);
            cells_set(&mut z.def, m);
        }
        self.stats.rzs_quiet[0] += 1;
        self.stats.rzs_quiet[1] += out;
        self.stats.rzs_quiet[2] += inside;
        z.normalize();
        Ok(z)
    }

    /// The transfer lemma for `pr` against template `pt` (both attacker to move, `pt` proven), tried at `site`
    /// (`SITE_PASS` ...): checks the stones first, then the template's proof zone (computed once per template).
    /// `Made`: `pr` is proven by transfer (stored as `TRANSFERRED`, with the template's first move, and its zone
    /// memoized; the table is marked `PROOFS_TRANSFER` first); `Known`: `pr` was proven already (nothing tried or
    /// written, and not a transfer for the counters); `No`: not proven here.
    pub(super) fn try_transfer(&mut self, pr: &mut Position, pt: &mut Position, depth: usize, site: u8) -> Transfer {
        if self.o.zone_transfer == 0 || self.o.threat_mode {
            return Transfer::No;
        }
        // proven already (by another thread, or a reply proven since): nothing to write, and its own entry (a
        // replayable tree) must not give way to a treeless `TRANSFERRED` one (`Table::put` lets a proof replace a
        // proof)
        if self.tt.get(pr.tkey()).is_some_and(|e| e.pn == 0) {
            return Transfer::Known;
        }
        let relaxed = self.o.zone_transfer >= 2;
        let def = 3 - self.attacker;
        let f = match extra_defender_stones(pr, pt, def) {
            Some(f) if !f.is_empty() => f,
            _ => {
                self.stats.transfer_why[0] += 1;
                return Transfer::No;
            }
        };
        // the stone conditions first (no zone needed): isolated, or (b) and (c) for the stones alone
        if !(if relaxed { relaxed_ok(pr, &f, &Zone::default()) } else { isolated(pr, &f) }) {
            self.stats.transfer_why[1] += 1;
            return Transfer::No;
        }
        // every caller passes a proven template; one lost from the table since is not a try
        let Some(et) = self.tt.get(pt.tkey()).filter(|e| e.pn == 0 && e.width != LOADED) else { return Transfer::No };
        self.stats.transfer_tries += 1;
        let chained = et.width == TRANSFERRED;
        let Some(zr) = self.proof_zone(pt, depth) else {
            self.stats.transfer_why[2] += 1;
            if self.o.rzs > 0 {
                self.stats.rzs_nozone[self.zfail_kind()] += 1;
            }
            return Transfer::No;
        };
        self.stats.transfer_chained[0] += chained as u64;
        let z = zr.zone();
        if !(if relaxed { relaxed_ok(pr, &f, &z) } else { strict_ok(pr, &f, &z) }) {
            self.stats.transfer_why[3] += 1;
            return Transfer::No;
        }
        self.stats.transfer_hits += 1;
        self.stats.transfer_site[site as usize] += 1;
        self.stats.transfer_multi += (f.len() > 1) as u64;
        self.stats.transfer_chained[1] += chained as u64;
        self.stats.rzs_layered += (z.q > 0) as u64;
        let best = actual_move(pt, et.best);
        // marked first, so that a proofs file holding this proof (or one above it) records the mode
        self.tt.table.mark_uncertified(PROOFS_TRANSFER);
        self.tt.put(pr.tkey(), Entry { pn: 0, dn: INF, best: canon_move(pr, best), width: TRANSFERRED, work: 0 });
        // the template's proof, so its zone, with the extra stones as attacker cells (module docs)
        if self.tzones.len() >= TZONES_MAX {
            self.tzones.clear();
        }
        let zt = zr.with(&f);
        if self.o.rzs > 0 {
            let mut m = self.tt.table.tzones.lock().unwrap();
            if m.len() >= 4 * TZONES_MAX {
                m.clear();
            }
            m.insert(pr.keys[0], zt.clone());
        }
        self.tzones.insert(pr.keys[0], zt);
        if let Some(log) = &mut self.transfer_log {
            if log.sources.len() < log.max_sources {
                log.sources.insert(pr.keys[0], Box::new(pt.clone()));
            }
            let k = TransferLog::class(site, f.len(), chained);
            log.made[k] += 1;
            if log.kept[k] < log.max_pairs {
                log.kept[k] += 1;
                log.pairs.push(LoggedTransfer { real: Box::new(pr.clone()), template: Box::new(pt.clone()), site, stones: f.len(), chained, layers: z.q });
            }
        }
        Transfer::Made
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Player 1 stones `p1` and Player 2 stones `p2`, played alternately from Player 1, after `caps` captures by
    /// Player 2 in the corners (as in tests/capture_threats.rs).
    fn build(p1: &[(usize, usize)], p2: &[(usize, usize)], caps: usize) -> Position {
        let mut p = Position::new(false);
        for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
            for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
                p.make(c);
            }
        }
        assert_eq!(p.captures[2] as usize, caps);
        for i in 0..p1.len().max(p2.len()) {
            if let Some(&(x, y)) = p1.get(i) {
                p.make(idx(x, y));
            }
            if let Some(&(x, y)) = p2.get(i) {
                p.make(idx(x, y));
            }
        }
        p
    }

    fn opts(capture_threats: bool) -> ProveOpts {
        ProveOpts { probe_nodes: 5000, zone_transfer: 1, capture_threats, ..Default::default() }
    }

    /// A proof by a continuous-four win that needs a capture threat (Player 2, four captures, plays J10 against
    /// two pairs at once) has no zone: the transfer lemma covers fours-only VCF trees.
    #[test]
    fn capture_threat_vcf_proof_has_no_zone() {
        let p1 = [(10, 9), (11, 9), (9, 10), (9, 11), (0, 12), (6, 16)];
        let p2 = [(3, 14), (15, 4), (15, 15), (14, 10), (4, 9)];
        let mut p = build(&p1, &p2, 4);
        assert_eq!(p.to_move, 2);
        let tt = Table::with_bytes(1 << 22);
        let mut d = Dfpn::new(&tt, 2, opts(true));
        d.limit = 20_000;
        assert_eq!(d.solve(&mut p), Some(true));
        assert!(d.entry(&p).is_some_and(|e| e.pn == 0 && e.best == NOMOVE), "proven by the continuous-four test");
        assert!(d.proof_zone(&mut p, 0).is_none());
        assert_eq!(d.stats.zone_capture, 1);
        // memoized: no second walk
        assert!(d.proof_zone(&mut p, 0).is_none());
        assert_eq!((d.stats.zone_capture, d.stats.zone_walks), (1, 1));
    }

    /// A defender node forced by a capture win (Player 2, four captures, can take a pair; no four) gives no zone;
    /// without capture threats the same node is a zone node and is walked as before.
    #[test]
    fn capture_win_forced_node_has_no_zone() {
        let p1 = [(10, 9), (11, 9), (4, 5), (3, 12), (4, 12), (5, 12)];
        let p2 = [(9, 9), (5, 5), (6, 5), (16, 2), (2, 16), (16, 16)];
        let mut p = build(&p1, &p2, 4);
        assert!(p.to_move == 1 && p.n4(2) == 0 && p.winning_move(2) == Some(idx(12, 9)));
        let tt = Table::with_bytes(1 << 22);
        let mut d = Dfpn::new(&tt, 2, opts(true));
        assert!(d.capture_win_threat(&p, 2));
        let mut budget = 1000;
        assert_eq!(d.zone_walk(&mut p, 0, &mut budget).err(), Some(ZFail::NoZone));
        assert_eq!(d.stats.zone_capture, 1);
        let mut d = Dfpn::new(&tt, 2, opts(false));
        assert!(!d.capture_win_threat(&p, 2));
        let mut budget = 1000;
        let _ = d.zone_walk(&mut p, 0, &mut budget);
        assert_eq!(d.stats.zone_capture, 0);
    }
}
