//! Job-level proof-number search over a persistent top tree (as Wu and colleagues solved Connect6 openings).
//!
//! `dfpn-opening` proves every reply at one defender node, and a human picks the next root when a reply stays
//! open. Here the top of the proof tree is explicit and searched best first:
//! * OR nodes (the attacker to move) take the attacker's candidates from the solver's own move generator, best
//!   first, with progressive widening: the next candidate becomes a child when the active ones look hard (their
//!   proof numbers grew well past what they started at) or are all disproved within the width;
//! * AND nodes (the defender to move) cover every legal reply, reduced by the position's exact symmetries (its
//!   stabilizer) only. They are expanded the `dfpn-opening` way: the pass position (the defender passes) is
//!   proven first (by the AND leaf's own job, a continuous-four test, or else as an explicit "pass child"), its
//!   proof is replayed against every reply, and only the replies the replay does not cover become explicit
//!   children;
//! * leaves are evaluated by bounded df-pn jobs (`Dfpn` on the one shared `Table`, a MID-call budget each). A
//!   job's result sets the leaf's numbers: proven, open (the job root's pn and dn), or disproved within the
//!   width, which is not a real disproof and only raises the leaf's proof number (`wd_pn`) so it gets expanded;
//! * N workers each take a most-proving leaf that no other worker holds (virtual loss by exclusion), run the
//!   job, and back the numbers up to the root.
//!
//! Soundness: a node is proven only (a) by a df-pn proof of its position (a job, or one already in the table),
//! (b) by a replay of another position's proof (`Dfpn::replay` re-checks every step against this position; with
//! `--twin-replay`, also a mirror or shift twin's proof through a cell map, `Dfpn::replay_mapped`, whose repairs are
//! df-pn searches of the real positions), (c)
//! at once (the attacker has five, five captures, or a winning move), or (d) through the tree: an OR node when
//! one child is proven, an AND node when its replies were all examined at expansion and every one not proven
//! there is an explicit child that is proven. A tree-proven node is written to the table as a proof, so jobs and
//! replays elsewhere can use it. The only disproofs taken as real are the defender's forced wins (an immediate
//! win, or the table's every-width disproofs: the defender's continuous fours). `verify` re-checks a proven
//! tree: every legal reply at every AND node (no symmetry reduction) either is an explicit child that is checked
//! in turn, or is re-proved by the zone-free checker (df-pn with every quiet defender node full width, no pass
//! proofs, its own table). The checker's continuous-four solver is the fours-only one by default (no capture
//! threats, `CheckOpts::new`), so a leaf the jobs proved through a capture-threat VCF is re-proved without it;
//! `--check-capture-threats` shares the jobs' solver instead (cheaper on capture-win lines, less independent).
//!
//! The jobs run only certified modes: a tree refuses `ProveOpts::threat_mode` (VCT zones) and
//! `ProveOpts::zone_transfer` (proof transfer), since the tree file does not record the mode and its proofs
//! would pass as ordinary ones (`Tree::new`, `Tree::from_text`).
//!
//! An AND node counts as expanded (`replies_done`) only once every open reply is a child, and a tree proof of it
//! also needs its reply accounting to add up (`n_cheap` + children = `n_replies`).
//!
//! Persistence: `Tree::to_text` / `Tree::from_text` (one line per node, a node count and an `end` line, the
//! engine's soundness epoch; the loader checks the whole structure and refuses anything inconsistent), and the
//! table's proofs through `save_tree_proofs`: the shared proofs file (`Table::save_proofs_with`, format 3, which
//! records the proof epoch, the rules and whether the file is complete) with every proof kept, plus a `.meta`
//! sidecar binding them to this engine epoch, rule and attacker. `load_tree_proofs` reloads them
//! (`Table::load_proofs_with`: a file of another proof epoch or rule is refused), and a complete file's proofs
//! load replayable, so that templates proven before a restart can still be replayed.
//!
//! Mode tags (hygiene, src/hygiene.rs): the tree file records the infinite-board mode its proofs rest on (a `mode`
//! line: the run's own mode, plus the taint of every proofs file and tree loaded into the table), the proofs file
//! records it in its header, and the `.meta` sidecar repeats it. A tree also records the uncertified-mode flags
//! of its table (an `uncertified` line, e.g. Gomoku mode's), which a resume takes back into the table. A run
//! without infinite-board options resumes only a tree tagged strict, or an untagged (legacy) one on the strict
//! whitelist (`dfpn-tree --resume`, cmds8.rs); `--verify` re-proves every reply and needs no tag, but refuses the
//! infinite-board options itself (`verify_at`).
use crate::board::*;
use crate::dfpn::{Dfpn, Entry, INF, LoadOpts, NOMOVE, PROOF_EPOCH, ProofsLoaded, ProofsSaved, SaveOpts, Table, table_key};
use crate::prove::ProveOpts;
use crate::threat::{Vcf, flip_side};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// no node (the root's parent, an AND node without a pass child)
pub const NONE: u32 = u32::MAX;
/// the move of a pass child
pub const PASS: u16 = u16::MAX - 1;
/// width tag of table entries that hold for every width (`ANYW` in dfpn.rs)
const ANYW: u8 = 255;
/// effort recorded with tree proofs written to the table: kept over everything a search writes
const TREE_WORK: u32 = 1 << 24;
/// first line of a tree file
pub const FORMAT: &str = "pente-ptree 2";
/// The engine's soundness epoch, saved with every tree and proofs file: a resume refuses files of another epoch.
/// Change it whenever a soundness fix (in df-pn, the zones, the replay or the tree) makes earlier proofs suspect,
/// and with every `dfpn::PROOF_EPOCH` bump (checked below). "pe2": proof epoch 2 (capture threats in the threat
/// solvers and df-pn's forced nodes, proof transfer, the shared format 3 proofs files; before it "zf1", proofs
/// made after the VCF zone fix 8f2b0f2); "ptree2": the tree's AND-expansion fix.
pub const ENGINE_EPOCH: &str = "pe2-ptree2";
const _: () = assert!(PROOF_EPOCH == 2, "dfpn::PROOF_EPOCH changed: change ptree::ENGINE_EPOCH with it");

/// How a node was decided.
pub mod how {
    pub const OPEN: u8 = 0;
    /// a df-pn job on the node
    pub const JOB: u8 = 1;
    /// a proof already in the table when the node was created (another job, a transposition, a replay), or
    /// stored there by another worker while the node's own job ran (`job_result`)
    pub const TABLE: u8 = 2;
    /// a proven sibling's proof, replayed here
    pub const REPLAY: u8 = 3;
    /// through its children
    pub const TREE: u8 = 4;
    /// the attacker has won or wins with one move
    pub const IMMEDIATE: u8 = 5;
    /// the defender wins by force (at once, or by continuous fours): a real disproof
    pub const DISPROVED: u8 = 6;
    pub fn name(h: u8) -> &'static str {
        ["open", "job", "table", "replay", "tree", "immediate", "disproved"].get(h as usize).copied().unwrap_or("?")
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum State {
    /// created, no job yet (its numbers may come from the table)
    Fresh,
    /// evaluated by jobs (or decided at creation), not expanded
    Leaf,
    Expanded,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Node {
    pub parent: u32,
    /// the move from the parent, `PASS` for a pass child, `NOMOVE` at the root
    pub mv: u16,
    /// the attacker is to move
    pub or: bool,
    pub state: State,
    pub pn: u32,
    pub dn: u32,
    pub how: u8,
    /// OR nodes: the first `children.len()` candidates, in order; AND nodes: the explicit replies
    pub children: Vec<u32>,
    /// jobs run on this node as a leaf (interrupted ones not counted), their MID calls and seconds
    pub jobs: u32,
    pub calls: u64,
    pub secs: f64,
    /// the proof number after the first job (0: none yet); OR widening compares children against it
    pub init_pn: u32,
    /// the last job (or the table) disproved it within the attacker's width
    pub wd: bool,
    /// OR nodes: candidate moves best first, the generator width that gave them, and whether a wider one
    /// would add none
    pub cands: Vec<u16>,
    pub gen_width: u16,
    pub exhausted: bool,
    /// AND nodes: the pass child, whether the replies have been expanded, how many replies (classes) there were
    /// then, and how many were proven at expansion (at once, by the table or by replaying the pass proof)
    pub pass: u32,
    pub replies_done: bool,
    pub n_replies: u32,
    pub n_cheap: u32,
    /// a worker holds the node (a job on it, or its expansion)
    pub busy: bool,
    /// a worker is widening its candidate list (other children stay available)
    pub gen_busy: bool,
    /// `--dag` only: this node's position (up to symmetry) is owned by another node, whose numbers it mirrors
    /// and whose subtree is searched for it (NONE: an ordinary node). Not saved: a reloaded tree re-derives it.
    pub alias: u32,
}

impl Node {
    fn new(parent: u32, mv: u16, or: bool) -> Node {
        Node {
            parent,
            mv,
            or,
            state: State::Fresh,
            pn: 1,
            dn: 1,
            how: how::OPEN,
            children: Vec::new(),
            jobs: 0,
            calls: 0,
            secs: 0.0,
            init_pn: 0,
            wd: false,
            cands: Vec::new(),
            gen_width: 0,
            exhausted: false,
            pass: NONE,
            replies_done: false,
            n_replies: 0,
            n_cheap: 0,
            busy: false,
            gen_busy: false,
            alias: NONE,
        }
    }
    pub fn decided(&self) -> bool {
        self.pn == 0 || self.dn == 0
    }
}

/// A pass child that will give no proof: really disproved, or unprovable in this tree (proof number INF, and no
/// wider candidate list on the way).
fn pass_dead(p: &Node) -> bool {
    p.dn == 0 || (p.pn >= INF && !p.gen_busy)
}

/// Settings of the tree search; `job` are the df-pn settings of every job.
#[derive(Clone, Debug)]
pub struct TreeOpts {
    pub job: ProveOpts,
    /// MID calls of an OR leaf's (or a pass child's) first job; each further job on the same leaf doubles it,
    /// `max_doublings` times at most (so the doubling only acts with `expand_after` above 1, on pass children of a
    /// higher order than `pass_expand_order`, or on leaves re-evaluated after a change of width)
    pub job_nodes: u64,
    /// MID calls of an AND leaf's first job (doubled as `job_nodes` is); 0: `job_nodes` (as before these prices, so
    /// `--job-nodes` alone still sets every leaf's budget)
    pub and_job_nodes: u64,
    pub max_doublings: u32,
    /// jobs on an open leaf before it is expanded (a disproof within the width expands it at once)
    pub expand_after: u32,
    /// OR expansion: candidates made children at once, and the generator's width (doubled when they run out)
    pub or_start: usize,
    pub or_cands: usize,
    /// rank OR candidates by a short engine search (the generator's `engine_plies`)
    pub or_engine: bool,
    /// the next OR candidate's proof number: this times the mean first-job proof number of the live children
    pub widen_factor: u32,
    /// added to an AND node's proof number while its pass child is open (the replies the pass proof will not
    /// cover): `pass_cost` times `pass_growth` to the power (k - 1), k the pass child's order (the passes on the
    /// line from the root to it, itself included), so passes nested in pass subtrees can cost more and more
    pub pass_cost: u32,
    pub pass_growth: u32,
    /// pass children of an order above this are never expanded: they get `pass_jobs` jobs (the budget doubling
    /// each time) and are then spent, and their AND node goes to the forced reply stage
    pub pass_expand_order: u32,
    pub pass_jobs: u32,
    /// proof number of an AND node whose pass child is spent or unprovable (proof number INF): parked until
    /// nothing cheaper is left, when the forced reply stage makes every open reply explicit; 0: `wd_pn` (as before)
    pub park_pn: u32,
    /// proof number of an AND node whose pass child is proven (its replay stage is next); 0: `pass_cost` (as before)
    pub replay_pn: u32,
    /// proof number of a leaf disproved within the width: `wd_pn` times `wd_growth` to the power of its wd depth
    /// (the OR nodes above it, passes left out, that were expanded without an open first job: with
    /// `expand_after` 1, the ones expanded because they were disproved within the width; at most 8)
    pub wd_pn: u32,
    pub wd_growth: u32,
    /// the least proof number of a new open reply (an explicit child of an AND node, not its pass child, with no
    /// result of its own yet)
    pub reply_pn: u32,
    /// an OR node whose active children are all dead prices its next candidate at its own price as a leaf
    /// (`virtual_pn`); false: at 1
    pub own_price_next: bool,
    /// a pass child disproved within the width is expanded like any OR leaf (when its order allows); false: it is
    /// spent at once
    pub expand_wd_pass: bool,
    /// a candidate list shorter than the width asked for counts as used up; false: only a wider list that adds
    /// nothing does
    pub short_lists_end: bool,
    /// replay budget (steps) per reply when an AND node's pass proof is replayed
    pub replay_budget: i64,
    /// proven siblings whose proofs are replayed into a reply before its first job, and into the nearest open
    /// siblings after a proof; budget per replay
    pub sib_replays: usize,
    pub sib_budget: i64,
    /// the jobs' failure memo and replay give-up settings (None: `Dfpn`'s defaults)
    pub memo_bits: Option<u32>,
    pub giveup: Option<(u32, u32)>,
}

/// The selection of the tree before 30 November: `TreeOpts::default` keeps it, so a tree resumed with the default
/// settings is searched as before. `TreeOpts::new_prices` has the selection prices of 30 November.
impl Default for TreeOpts {
    fn default() -> Self {
        let job = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, loaded_hints: true, ..Default::default() };
        TreeOpts {
            job,
            job_nodes: 200_000,
            and_job_nodes: 0,
            max_doublings: 3,
            expand_after: 1,
            or_start: 3,
            or_cands: 24,
            or_engine: false,
            widen_factor: 3,
            pass_cost: 150,
            pass_growth: 1,
            pass_expand_order: u32::MAX,
            pass_jobs: 2,
            park_pn: 0,
            replay_pn: 0,
            wd_pn: 3000,
            wd_growth: 1,
            reply_pn: 1,
            own_price_next: false,
            expand_wd_pass: true,
            short_lists_end: false,
            replay_budget: 20_000,
            sib_replays: 6,
            sib_budget: 20_000,
            memo_bits: None,
            giveup: None,
        }
    }
}

impl TreeOpts {
    /// The selection prices of 30 November (`dfpn-tree --tree-prices new`): AND jobs of 20,000 MID calls; passes
    /// at 3,000 times 4 per nested pass, pass children above order 1 never expanded (2 jobs, then the AND node is
    /// parked at 100,000 until its forced reply stage), a pass child disproved within the width never expanded,
    /// a proven pass at 100 until its replay; fresh replies at least 20; an OR node whose active children are all
    /// dead prices its next candidate at its own leaf price; short candidate lists end the candidates. The
    /// planned `wd_growth` 3 is left at 1: it lost badly on the H10 positions in the A/B of 30 November (see
    /// docs/solving-strategies.md, "Selection prices"). None of these decides a node: only open proof numbers,
    /// job budgets and the next node to work on change.
    pub fn new_prices() -> TreeOpts {
        TreeOpts {
            and_job_nodes: 20_000,
            pass_cost: 3000,
            pass_growth: 4,
            pass_expand_order: 1,
            pass_jobs: 2,
            park_pn: 100_000,
            replay_pn: 100,
            wd_growth: 1,
            reply_pn: 20,
            own_price_next: true,
            expand_wd_pass: false,
            short_lists_end: true,
            ..TreeOpts::default()
        }
    }

    /// MID calls of an AND leaf's first job: `and_job_nodes`, or `job_nodes` when it is 0.
    pub fn and_budget(&self) -> u64 {
        if self.and_job_nodes == 0 { self.job_nodes } else { self.and_job_nodes }
    }

    /// Proof number of an AND node whose pass child is spent or unprovable: `park_pn`, or `wd_pn` when it is 0.
    pub fn park_price(&self) -> u32 {
        if self.park_pn == 0 { self.wd_pn } else { self.park_pn }
    }

    /// Proof number of an AND node whose pass child is proven: `replay_pn`, or `pass_cost` when it is 0.
    pub fn replay_price(&self) -> u32 {
        if self.replay_pn == 0 { self.pass_cost } else { self.replay_pn }
    }
}

/// What the table (or the rules) say about a position before any job.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Prior {
    Proven(u8),
    Disproved,
    /// disproved within the jobs' width
    Wd,
    Open(u32, u32),
    Unknown,
}

/// The prior of `pos` for attacker `att`, with table entries of width `width` (and every-width ones).
pub fn prior(tt: &Table, pos: &Position, att: u8, width: u8) -> Prior {
    if pos.winner != 0 {
        return if pos.winner == att { Prior::Proven(how::IMMEDIATE) } else { Prior::Disproved };
    }
    if pos.winning_move(pos.to_move).is_some() {
        return if pos.to_move == att { Prior::Proven(how::IMMEDIATE) } else { Prior::Disproved };
    }
    match tt.get(table_key(pos, att)) {
        Some(e) if e.pn == 0 => Prior::Proven(how::TABLE),
        Some(e) if e.dn == 0 && e.width == ANYW => Prior::Disproved,
        Some(e) if e.dn == 0 && e.width == width => Prior::Wd,
        Some(e) if e.width == width || e.width == ANYW => Prior::Open(e.pn.clamp(1, INF - 1), e.dn.clamp(1, INF - 1)),
        _ => Prior::Unknown,
    }
}

/// The defender's replies at `pos`: every legal move, one per class of the position's symmetries (moves that
/// a symmetry of the position maps onto each other give the same position up to that symmetry). Within a class
/// the lowest cell is kept.
pub fn sym_replies(pos: &Position) -> Vec<u16> {
    sym_replies_q(pos, !crate::ib::get().near_quiet)
}

/// `sym_replies`, with `quiet` saying whether `--near` may drop far replies here (`--near-quiet`: only at a quiet
/// AND node, `ib_quiet`; without it always).
pub fn sym_replies_q(pos: &Position, quiet: bool) -> Vec<u16> {
    let t = tables();
    let stab = pos.stabilizer();
    let mut rs: Vec<u16> = pos.legal_moves().into_iter().filter(|&c| stab.iter().all(|&s| t.sym[s][c] as usize >= c)).map(|c| c as u16).collect();
    // infinite-board mode (src/ib.rs): far replies dropped, classes of the lattice stabilizer merged
    let o = crate::ib::get();
    if o.active() {
        use crate::ib::*;
        TREE_REPLIES.fetch_add(rs.len() as u64, Relaxed);
        // `--near-quiet`, `--near-last`: the defender's captures are always kept
        let mut caps: Vec<u16> = Vec::new();
        if quiet && ((o.near > 0 && (o.near_quiet || o.near_last > 0 || o.keep_counters)) || o.box_w > 0) {
            crate::ib::kept_replies(pos, &mut caps);
        }
        // `--box W` (A9): quiet replies inside the box, captures kept
        if o.box_w > 0 && quiet {
            rs.retain(|&c| in_box(c as usize, o.box_w) || caps.contains(&c));
        }
        let mask = if o.near > 0 && quiet { near_mask(pos, o.near, o.near_last) } else { None };
        let near_ok = |c: u16| {
            o.near == 0
                || !quiet
                || caps.contains(&c)
                || match &mask {
                    Some(m) => m[c as usize],
                    None => is_near(pos, c as usize, o.near),
                }
        };
        if o.near > 0 && quiet {
            let n0 = rs.len();
            rs.retain(|&c| near_ok(c));
            TREE_NEAR_SKIPPED.fetch_add((n0 - rs.len()) as u64, Relaxed);
        }
        if o.lattice {
            let ls = stabilizer(pos);
            if ls.len() > stab.len() {
                let n0 = rs.len();
                if o.rep_centre {
                    // `--lattice-rep-centre`: the class member nearest the centre, from every (near) legal move (the
                    // board's own symmetry classes above keep their lowest cell, which need not be that member)
                    rs = pos.legal_moves().into_iter().map(|c| c as u16).filter(|&c| near_ok(c) && rep_centre(&ls, c as usize) == c as usize).collect();
                } else {
                    rs.retain(|&c| rep(&ls, c as usize) == c as usize);
                }
                TREE_LAT_NODES.fetch_add(1, Relaxed);
                TREE_LAT_MERGED.fetch_add(n0.saturating_sub(rs.len()) as u64, Relaxed);
            }
        }
    }
    rs
}

/// `--near-quiet` (src/ib.rs): whether the tree may drop far replies at AND position `pos`: it is quiet (no four
/// or capture win to answer, no continuous-four win for the attacker after a pass), as df-pn's quiet nodes. Always
/// true without the flag (no search then).
pub fn ib_quiet(d: &mut Dfpn, pos: &Position) -> bool {
    if !crate::ib::get().near_quiet {
        return true;
    }
    let mut p = pos.clone();
    let lim = d.limit;
    d.limit = u64::MAX;
    let q = d.quiet_defender(&mut p);
    d.limit = lim;
    q
}

/// The attacker's candidates at `pos` (attacker to move), best first: the df-pn move generator's list at width
/// `width` (must-defend zones, hidden threats and forced replies included; `order::base_cands`), or with
/// `--or-portfolio` / `--book` the portfolio order (`order::order_cands`: book, table-proven, engine, capture
/// exchange, pass-win probe and static lists merged).
pub fn gen_cands(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool) -> Vec<u16> {
    crate::order::order_cands(tt, pos, att, job, width, engine)
}

/// Writes a proof of `pos` (attacker `att`) to the table: `best` is the attacker's move (`NOMOVE` at a defender
/// node), stored in the canonical orientation as df-pn does.
pub fn put_proof(tt: &Table, pos: &Position, att: u8, best: u16) {
    let b = if best == PASS { NOMOVE } else { crate::dfpn::canon_move(pos, best) };
    tt.put(table_key(pos, att), Entry { pn: 0, dn: INF, best: b, width: ANYW, work: TREE_WORK });
}

/// Reloads a proofs file written by `save_tree_proofs` (`Table::load_proofs_with`): format 3 of this prover's
/// proof epoch, made under `tournament`'s rule (a file that records the other rule, another epoch, or an older
/// format is refused, as is a damaged one). A complete file, which the tree always writes, loads as ordinary
/// proofs: a template reloaded here is replayed like a fresh one. A replay re-checks every step, so this is
/// sound; it only fails where the file lacks a descendant, which is why the tree saves every proof. A partial
/// file's proofs load tagged `LOADED` (proven; replayed only as move hints, `ProveOpts::loaded_hints`).
pub fn load_tree_proofs(tt: &Table, path: &str, tournament: bool) -> std::io::Result<ProofsLoaded> {
    tt.load_proofs_with(path, LoadOpts { tournament: Some(tournament), ..LoadOpts::default() })
}

/// Writes `bytes` to `path` through a temporary file that is flushed to disk before the rename, so a crash leaves
/// either the old file or the whole new one.
pub fn write_synced(path: &str, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    let tmp = format!("{path}.tmp");
    {
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(bytes)?;
        f.sync_all()?;
    }
    std::fs::rename(&tmp, path)
}

/// The sidecar of a tree's proofs file: the engine epoch, rule and attacker its proofs were made under.
fn proofs_meta(tournament: bool, attacker: u8) -> String {
    format!("pente-ptree-proofs {ENGINE_EPOCH} rule {} attacker {attacker}", if tournament { "tournament" } else { "free" })
}

/// Saves every proof in the table (`Table::save_proofs_with`, format 3, no work threshold or cap: cheap proofs too,
/// so the file is complete and templates replay after a reload; the proof epoch and `tournament`'s rule are
/// recorded; the file is flushed to disk before it is renamed into place), and the `<path>.meta` sidecar that
/// `check_proofs_meta` reads.
pub fn save_tree_proofs(tt: &Table, path: &str, tournament: bool, attacker: u8) -> std::io::Result<ProofsSaved> {
    let r = tt.save_proofs_with(path, SaveOpts { min_work: 0, max: usize::MAX, tournament: Some(tournament) })?;
    // the mode line (and the whitelist that admitted untagged inputs, if one did) is informational: the proofs
    // header is authoritative; `check_proofs_meta` reads the first line only
    let wl = crate::hygiene::whitelist_note().map(|w| format!("whitelist {w}\n")).unwrap_or_default();
    write_synced(&format!("{path}.meta"), format!("{}\nproofs {}\nmode {}\n{wl}", proofs_meta(tournament, attacker), r.saved, crate::hygiene::mode_line(r.mode)).as_bytes())?;
    Ok(r)
}

/// Whether the proofs file at `path` was saved by a tree of this engine epoch, rule and attacker (its `.meta`
/// sidecar). Err: missing or different.
pub fn check_proofs_meta(path: &str, tournament: bool, attacker: u8) -> Result<(), String> {
    let m = std::fs::read_to_string(format!("{path}.meta")).map_err(|e| format!("{path}.meta: {e} (proofs of unknown origin)"))?;
    let want = proofs_meta(tournament, attacker);
    if m.lines().next().map(str::trim) != Some(want.as_str()) {
        return Err(format!("{path} was saved as \"{}\", this run needs \"{want}\"", m.lines().next().unwrap_or("").trim()));
    }
    Ok(())
}

fn mv_name(m: u16) -> String {
    if m == PASS {
        "pass".to_string()
    } else if m == NOMOVE {
        "-".to_string()
    } else {
        cell_name(m as usize)
    }
}

fn num(v: u32) -> String {
    if v >= INF { "inf".to_string() } else { v.to_string() }
}

/// Work a worker takes from the tree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Act {
    /// a df-pn job on a leaf
    Eval,
    /// an OR leaf gets its candidate list and first children
    ExpandOr,
    /// an OR node's candidates ran out: a wider list
    Widen,
    /// an AND leaf: replay the pass proof if it is proven, else make the pass child
    ExpandAnd,
    /// an AND node whose pass child is proven: replay its proof against every reply
    Replay,
    /// the next OR candidate becomes a child (done in the tree, no job)
    Activate,
    /// a new proof replayed into the nearest open siblings
    Push,
    /// open nodes near the root replayed from their proven mirror or shift twins (`ProveOpts::twin_sweep`)
    Twin,
}

/// What a job needs, copied out of the tree.
pub enum Input {
    Eval { pos: Position, budget: u64, sibs: Vec<Position> },
    Gen { pos: Position, width: usize },
    /// `force`: go to the reply stage even without a pass proof in the table (the replies it does not cover stay
    /// open); `repro`: the pass child is proven, so a lost pass proof is first searched for again
    And { pos: Position, force: bool, repro: bool },
    Push { tpl: Position, targets: Vec<(u32, Position)> },
    /// open nodes with a proven twin (twin.rs): each replayed from its twins
    Twin { targets: Vec<(u32, Position)> },
}

/// What a job found.
pub enum Outcome {
    Eval { r: Option<bool>, pn: u32, dn: u32, universal: bool, how: u8, calls: u64, secs: f64, interrupted: bool },
    Cands { cands: Vec<u16>, width: usize, secs: f64 },
    Pass { prior: Prior },
    Replies { replies: Vec<(u16, Prior)>, n: u32, cheap: u32, disproved: bool, tpl_ok: bool, calls: u64, secs: f64 },
    Push { proven: Vec<u32>, tried: Vec<u32>, calls: u64, secs: f64 },
    Interrupted,
}

pub struct Tree {
    /// (node, template key) pairs the twin sweep has tried (`twin_targets`); not saved
    pub twin_tried: std::collections::HashSet<(u32, u64)>,
    pub root_moves: Vec<usize>,
    pub tournament: bool,
    pub attacker: u8,
    pub nodes: Vec<Node>,
    pub o: TreeOpts,
    /// totals over every run of this tree (resumes included)
    pub jobs: u64,
    pub calls: u64,
    pub secs: f64,
    root: Position,
    /// transposition merging (`--dag`, off by default: None)
    dag: Option<Dag>,
    /// the mode tag `to_text` writes (`hygiene`): `TAGGED`, this run's infinite-board mode, and the taint of what
    /// its proofs rest on (the dfpn-tree save sets it from the table, `Table::save_mode`)
    pub mode: u16,
    /// the mode line the file had (`from_text`; None: a new tree, or a file written before mode tags)
    pub file_mode: Option<u16>,
    /// the uncertified-mode flags of the proofs this tree rests on (`dfpn::PROOFS_TRANSFER`, `PROOFS_GOMOKU`, ...):
    /// read from the file's `uncertified` line and set by the dfpn-tree save from the table (`Table::uncertified`);
    /// a resume marks the table with them
    pub uncertified: u8,
}

/// Transposition merging (`dfpn-tree --dag`): a new child whose position (table key: canonical over the
/// board's 8 symmetries) is already owned by an undecided node elsewhere in the tree becomes an alias of it
/// instead of a second copy: it mirrors the owner's numbers, and selection through it works on the owner's
/// subtree, so the position is searched once and both parents see its numbers. Pass children are never owners
/// or aliases (their numbers follow the pass rules of their AND node). An alias proven through its owner counts as
/// proven by the table (the owner's proof is there: a job's, a replay's, or a tree proof `backup` wrote).
#[derive(Default, Debug)]
struct Dag {
    /// table key -> the node that owns the position (the first undecided non-pass node made with it)
    owner: std::collections::HashMap<u64, u32>,
    /// owner -> its aliases
    aliases: std::collections::HashMap<u32, Vec<u32>>,
    /// aliases made (this run)
    merged: u64,
    /// `--dag-max`: siblings whose numbers come from one shared position count it once (`dag_sum`)
    max: bool,
}

/// The jobs' modes a tree takes: not VCT zones (`threat_mode`) or proof transfer (`zone_transfer`), whose proofs are
/// not certified (the tree file does not record the mode, so a tree grown with them would resume and verify as an
/// ordinary one).
///
/// The one exception is the RZS exploration mode (`ProveOpts::rzs` with proof transfer, `dfpn-tree --rzs`): such a
/// tree records the mode in its engine line (`engine_epoch`), so it never resumes or verifies as a certified
/// tree, and a certified tree never resumes in it; the proofs files it saves are marked uncertified
/// (`PROOFS_TRANSFER`) like every run with transfers.
pub fn check_job_modes(o: &TreeOpts) -> Result<(), String> {
    if o.job.threat_mode {
        return Err(format!("a proof tree does not take --threat (VCT zones): {}", crate::threat::VCT_ZONE_WARNING));
    }
    if o.job.zone_transfer > 0 && o.job.rzs == 0 {
        return Err("a proof tree does not take --zone-transfer (proof transfer): the transfer lemma's long checks have not run on this build".to_string());
    }
    Ok(())
}

/// The engine line a tree with these settings writes and accepts: `ENGINE_EPOCH`, tagged in the RZS exploration
/// mode (`check_job_modes`).
pub fn engine_epoch(o: &TreeOpts) -> String {
    if o.job.rzs > 0 && o.job.zone_transfer > 0 { format!("{ENGINE_EPOCH}+rzs-explore") } else { ENGINE_EPOCH.to_string() }
}

/// A root move token: a cell, or `pass` (the side to move passes: `PASS` in `Tree::root_moves`; E7's
/// (K10, pass) root, docs/lab/e7-pass.md).
pub fn parse_root_move(s: &str) -> Option<usize> {
    if s.trim().eq_ignore_ascii_case("pass") { Some(PASS as usize) } else { parse_cell(s) }
}

/// The root moves as text, `pass` for a root pass (read back by `parse_root_move`).
pub fn root_moves_text(m: &[usize]) -> String {
    m.iter().map(|&c| if c == PASS as usize { "pass".to_string() } else { cell_name(c) }).collect::<Vec<_>>().join(" ")
}

/// The root position: `Position::from_moves`, except that a `PASS` flips the side to move (`flip_side`, as at a
/// pass child) without placing a stone or counting a move.
pub fn root_position(moves: &[usize], tournament: bool) -> Result<Position, String> {
    if !moves.contains(&(PASS as usize)) {
        return Position::from_moves(moves, tournament);
    }
    let mut p = Position::new(tournament);
    for &m in moves {
        if m == PASS as usize {
            flip_side(&mut p);
            continue;
        }
        if let Some(why) = p.why_illegal(m) {
            return Err(format!("illegal move {} ({why})", if m < SIZE { cell_name(m) } else { m.to_string() }));
        }
        p.make(m);
    }
    Ok(p)
}

impl Tree {
    pub fn new(root_moves: &[usize], tournament: bool, attacker: u8, o: TreeOpts) -> Result<Tree, String> {
        check_job_modes(&o)?;
        let root = root_position(root_moves, tournament)?;
        if root.winner != 0 {
            return Err("the game is over at the root".to_string());
        }
        let or = root.to_move == attacker;
        Ok(Tree {
            root_moves: root_moves.to_vec(),
            tournament,
            attacker,
            nodes: vec![Node::new(NONE, NOMOVE, or)],
            o,
            jobs: 0,
            calls: 0,
            secs: 0.0,
            root,
            dag: None,
            twin_tried: Default::default(),
            mode: crate::hygiene::TAGGED | crate::hygiene::run_mode(),
            file_mode: None,
            uncertified: 0,
        })
    }

    fn width(&self) -> u8 {
        self.o.job.attacker_width.min(254) as u8
    }

    /// moves from the root to node `i` (`PASS` for a pass)
    pub fn path(&self, mut i: u32) -> Vec<u16> {
        let mut v = Vec::new();
        while i != 0 && i != NONE {
            v.push(self.nodes[i as usize].mv);
            i = self.nodes[i as usize].parent;
        }
        v.reverse();
        v
    }

    pub fn position(&self, i: u32) -> Position {
        let mut p = self.root.clone();
        for m in self.path(i) {
            if m == PASS { flip_side(&mut p) } else { p.make(m as usize) }
        }
        p
    }

    /// the moves to node `i` as text, "(root)" for the root
    pub fn line(&self, i: u32) -> String {
        let p = self.path(i);
        if p.is_empty() { "(root)".to_string() } else { p.iter().map(|&m| mv_name(m)).collect::<Vec<_>>().join(" ") }
    }

    pub fn root_status(&self) -> &'static str {
        let r = &self.nodes[0];
        if r.pn == 0 {
            "proven"
        } else if r.dn == 0 {
            "disproved"
        } else {
            "open"
        }
    }

    fn kind(&self, i: u32) -> &'static str {
        let n = &self.nodes[i as usize];
        if n.mv == PASS {
            "pass"
        } else if n.or {
            "or"
        } else {
            "and"
        }
    }

    /// How many passes the line from the root to node `i` has, node `i` included (a pass child's order).
    fn pass_order(&self, mut i: u32) -> u32 {
        let mut k = 0;
        while i != NONE {
            let n = &self.nodes[i as usize];
            k += (n.mv == PASS) as u32;
            i = n.parent;
        }
        k
    }

    /// How many nodes on the line from node `j` up to the root, node `j` included, are OR nodes (passes left out)
    /// expanded without an open first job: with `expand_after` 1, expanded because they were disproved within
    /// the width.
    fn wd_chain(&self, mut j: u32) -> u32 {
        let mut k = 0;
        while j != NONE {
            let a = &self.nodes[j as usize];
            k += (a.or && a.state == State::Expanded && a.init_pn == 0 && a.mv != PASS) as u32;
            j = a.parent;
        }
        k
    }

    /// Node `i`'s wd depth: `wd_chain` over its proper ancestors.
    fn wd_depth(&self, i: u32) -> u32 {
        let p = self.nodes[i as usize].parent;
        if p == NONE { 0 } else { self.wd_chain(p) }
    }

    /// `base` times `growth` to the power `exp`, saturating.
    fn scaled(base: u32, growth: u32, exp: u32) -> u64 {
        (base as u64).saturating_mul((growth as u64).saturating_pow(exp))
    }

    /// The proof number of a leaf disproved within the width at wd depth `depth`: `wd_pn` times `wd_growth` to
    /// the power `depth` (at most 8), strictly between 0 and INF.
    fn wd_price_at(&self, depth: u32) -> u32 {
        let v = Self::scaled(self.o.wd_pn, self.o.wd_growth, depth.min(8)).clamp(1, INF as u64 - 1) as u32;
        debug_assert!(v > 0 && v < INF);
        v
    }

    fn wd_price(&self, i: u32) -> u32 {
        self.wd_price_at(self.wd_depth(i))
    }

    /// The least proof number of a new open reply, strictly between 0 and INF.
    fn reply_floor(&self) -> u32 {
        let v = self.o.reply_pn.clamp(1, INF - 1);
        debug_assert!(v > 0 && v < INF);
        v
    }

    /// A pass child that gets no more work, so that its AND node goes to the forced reply stage (`pick`): an
    /// undecided leaf that was disproved within the width (unless `expand_wd_pass`: then it is never spent for
    /// that), or one of an order above `pass_expand_order` that has had its `pass_jobs` jobs.
    fn pass_spent(&self, p: u32) -> bool {
        let n = &self.nodes[p as usize];
        n.mv == PASS
            && n.state == State::Leaf
            && !n.decided()
            && ((n.wd && !self.o.expand_wd_pass) || (n.jobs >= self.o.pass_jobs && self.pass_order(p) > self.o.pass_expand_order))
    }

    fn add_child(&mut self, parent: u32, mv: u16, p: Prior) -> u32 {
        let or = if mv == PASS { true } else { !self.nodes[parent as usize].or };
        // an explicit reply of an AND node (not its pass child)
        let reply = mv != PASS && !self.nodes[parent as usize].or;
        let mut n = Node::new(parent, mv, or);
        match p {
            Prior::Proven(h) => {
                n.pn = 0;
                n.dn = INF;
                n.how = h;
                n.state = State::Leaf;
            }
            Prior::Disproved => {
                n.pn = INF;
                n.dn = 0;
                n.how = how::DISPROVED;
                n.state = State::Leaf;
            }
            Prior::Wd => {
                n.wd = true;
                // the new node's proper ancestors are `parent` and up
                n.pn = self.wd_price_at(self.wd_chain(parent));
                n.dn = 1;
                n.state = State::Leaf;
            }
            Prior::Open(pn, dn) => {
                n.pn = pn;
                n.dn = dn;
            }
            Prior::Unknown => {}
        }
        if reply && matches!(p, Prior::Unknown | Prior::Open(..)) {
            // a reply with no result of its own yet: the replies the pass proof did not cover are rarely cheap
            n.pn = n.pn.max(self.reply_floor());
        }
        let id = self.nodes.len() as u32;
        self.nodes.push(n);
        if mv == PASS {
            self.nodes[parent as usize].pass = id;
        } else {
            self.nodes[parent as usize].children.push(id);
        }
        if self.dag.is_some() && mv != PASS {
            let k = table_key(&self.position(id), self.attacker);
            self.dag_register(id, k);
        }
        id
    }

    /// `--dag`: turns transposition merging on. In a loaded tree every position held by two or more undecided
    /// nodes gets one owner (the copy with the most job work in its subtree, outside the subtrees already frozen
    /// under an alias) and the other copies become its aliases: a fresh copy simply mirrors it, an expanded one keeps
    /// its subtree in the file but frozen (selection goes to the owner instead). The tree's numbers are then
    /// recomputed. `max`: SNDA-style source detection in the sums (`dag_source`).
    pub fn enable_dag(&mut self, max: bool) {
        use std::collections::HashMap;
        self.dag = Some(Dag { max, ..Dag::default() });
        let (tk, _) = self.node_keys();
        let sc = self.subtree_calls();
        let nn = self.nodes.len();
        let mut depth = vec![0u32; nn];
        for i in 1..nn {
            depth[i] = depth[self.nodes[i].parent as usize] + 1;
        }
        let mut groups: HashMap<u64, Vec<u32>> = HashMap::new();
        for i in 1..nn {
            let n = &self.nodes[i];
            if n.mv != PASS && !n.decided() {
                groups.entry(tk[i]).or_default().push(i as u32);
            }
        }
        let mut gs: Vec<(u64, Vec<u32>)> = groups.into_iter().collect();
        // shallow groups first, so that a deeper group knows which of its copies sit in frozen subtrees
        gs.sort_unstable_by_key(|(k, g)| (g.iter().map(|&i| depth[i as usize]).min().unwrap_or(0), *k));
        for (k, g) in gs {
            let frozen = |t: &Tree, mut i: u32| {
                while i != NONE {
                    if t.nodes[i as usize].alias != NONE {
                        return true;
                    }
                    i = t.nodes[i as usize].parent;
                }
                false
            };
            let o = g.iter().copied().max_by_key(|&i| (!frozen(self, i), sc[i as usize], std::cmp::Reverse(i))).unwrap();
            self.dag.as_mut().unwrap().owner.insert(k, o);
            for &a in &g {
                if a != o {
                    let d = self.dag.as_mut().unwrap();
                    d.aliases.entry(o).or_default().push(a);
                    d.merged += 1;
                    self.nodes[a as usize].alias = o;
                }
            }
        }
        self.recompute_all();
        self.dag_sync_all();
    }

    /// (aliases made, aliases now, owners with aliases) with `--dag`, else None
    pub fn dag_stats(&self) -> Option<(u64, usize, usize)> {
        self.dag.as_ref().map(|d| (d.merged, d.aliases.values().map(|v| v.len()).sum(), d.aliases.len()))
    }

    /// Node `id` (with table key `k`, undecided, not a pass child) becomes an alias of the position's owner, or
    /// its owner when there is none (or the owner is decided).
    fn dag_register(&mut self, id: u32, k: u64) {
        let n = &self.nodes[id as usize];
        if n.mv == PASS || n.decided() || n.alias != NONE {
            return;
        }
        let owner = self.dag.as_ref().unwrap().owner.get(&k).copied();
        match owner {
            Some(o) if o != id && !self.nodes[o as usize].decided() && self.nodes[o as usize].alias == NONE => {
                let d = self.dag.as_mut().unwrap();
                d.aliases.entry(o).or_default().push(id);
                d.merged += 1;
                self.nodes[id as usize].alias = o;
                self.dag_mirror(id);
            }
            _ => {
                self.dag.as_mut().unwrap().owner.insert(k, id);
            }
        }
    }

    /// Alias `a` takes its owner's numbers. True if they changed.
    fn dag_mirror(&mut self, a: u32) -> bool {
        let o = self.nodes[a as usize].alias;
        let s = &self.nodes[o as usize];
        let (pn, dn, init_pn) = (s.pn, s.dn, s.init_pn);
        let wd = s.wd && s.state == State::Leaf && !s.decided();
        let n = &mut self.nodes[a as usize];
        let wd = wd && n.state != State::Expanded;
        let changed = n.pn != pn || n.dn != dn || n.wd != wd;
        n.pn = pn;
        n.dn = dn;
        n.init_pn = init_pn;
        n.wd = wd;
        n.how = if pn == 0 {
            how::TABLE
        } else if dn == 0 {
            how::DISPROVED
        } else {
            how::OPEN
        };
        if n.state == State::Expanded {
            // a copy merged at load keeps its (frozen) subtree
            n.wd = false;
        } else {
            n.state = if wd || pn == 0 || dn == 0 { State::Leaf } else { State::Fresh };
        }
        changed
    }

    /// `--dag-max`: the shared position (an alias's owner, or an owner) that child `c`'s numbers come from, found
    /// along its most-proving line (the least proof number at OR nodes, the least disproof number at AND nodes, the
    /// pass child before an AND node's replies); NONE if the line meets none. Siblings with the same source count
    /// it once: their maximum instead of their sum (Kishimoto's source node detection, SNDA).
    fn dag_source(&self, c: u32) -> u32 {
        let Some(d) = self.dag.as_ref() else { return NONE };
        let mut i = c;
        for _ in 0..64 {
            let n = &self.nodes[i as usize];
            if n.alias != NONE {
                return n.alias;
            }
            if d.aliases.contains_key(&i) {
                return i;
            }
            if n.decided() || n.state != State::Expanded {
                return NONE;
            }
            let next = if !n.or && !n.replies_done {
                n.pass
            } else if n.or {
                n.children.iter().copied().filter(|&c| !self.nodes[c as usize].decided()).min_by_key(|&c| self.nodes[c as usize].pn).unwrap_or(NONE)
            } else {
                n.children.iter().copied().filter(|&c| !self.nodes[c as usize].decided()).min_by_key(|&c| self.nodes[c as usize].dn).unwrap_or(NONE)
            };
            if next == NONE {
                return NONE;
            }
            i = next;
        }
        NONE
    }

    /// The sum of `val` over `kids`, with `--dag-max` counting the children of one source once (their maximum).
    fn dag_sum(&self, kids: &[u32], val: impl Fn(&Node) -> u32) -> u64 {
        let max = self.dag.as_ref().is_some_and(|d| d.max && !d.aliases.is_empty());
        if !max {
            return kids.iter().map(|&c| val(&self.nodes[c as usize]) as u64).sum();
        }
        let mut sum = 0u64;
        let mut by_src: Vec<(u32, u32)> = Vec::new();
        for &c in kids {
            let v = val(&self.nodes[c as usize]);
            let s = if v == 0 || v >= INF { NONE } else { self.dag_source(c) };
            if s == NONE {
                sum += v as u64;
            } else if let Some(e) = by_src.iter_mut().find(|e| e.0 == s) {
                e.1 = e.1.max(v);
            } else {
                by_src.push((s, v));
            }
        }
        sum + by_src.iter().map(|e| e.1 as u64).sum::<u64>()
    }

    /// Every alias takes its owner's numbers, and the tree is recomputed until nothing changes.
    fn dag_sync_all(&mut self) {
        // (the alias -> owner links and the children are acyclic, so this settles; `--dag-max` sources can move
        // with the numbers, so the rounds are capped)
        for _ in 0..64 {
            let al: Vec<u32> = self.dag.as_ref().map(|d| d.aliases.values().flatten().copied().collect()).unwrap_or_default();
            let mut changed = false;
            for a in al {
                changed |= self.dag_mirror(a);
            }
            if !changed {
                break;
            }
            for i in (0..self.nodes.len() as u32).rev() {
                self.recompute(i);
            }
        }
    }

    /// The proof number of an OR node's next candidate: when every active child is dead (disproved, within the
    /// width or for real, or unprovable in this tree: proof number INF), 1, or with `own_price_next` the node's
    /// own price as a leaf (its first-job proof number, or `wd_price` if it had no open first job); else
    /// `widen_factor` times the mean first-job proof number of the live children (so the next candidate is taken
    /// once the live ones have grown that much harder than they first looked); INF when there is none to add (or a
    /// wider list is being made). With `own_price_next` an expanded node whose children are all dead never costs
    /// less than it did as a leaf, and once the list is used up it rises to its cheapest child. Its children
    /// disproved within the width cost `wd_growth` times its own wd price: above 1 its candidates activate first;
    /// at 1 they tie, and the tie goes to the children (`pick` sorts the next candidate last among equals), which
    /// are then expanded before more candidates are taken.
    fn virtual_pn(&self, i: u32) -> u32 {
        let n = &self.nodes[i as usize];
        if n.gen_busy || (n.children.len() >= n.cands.len() && n.exhausted) {
            return INF;
        }
        let (mut sum, mut k, mut live) = (0u64, 0u64, false);
        for &c in &n.children {
            let c = &self.nodes[c as usize];
            if c.dn == 0 || c.wd || c.pn >= INF {
                continue;
            }
            live = true;
            if c.init_pn > 0 {
                sum += c.init_pn as u64;
                k += 1;
            }
        }
        if !live {
            if self.o.own_price_next { (if n.init_pn > 0 { n.init_pn } else { self.wd_price(i) }).clamp(1, INF - 1) } else { 1 }
        } else if k == 0 {
            INF - 1
        } else {
            (self.o.widen_factor as u64 * sum / k).clamp(1, INF as u64 - 1) as u32
        }
    }

    /// An expanded node's numbers from its children. Decided nodes and leaves keep theirs.
    fn recompute(&mut self, i: u32) {
        let n = &self.nodes[i as usize];
        // (`--dag`: an alias takes its owner's numbers, not its own children's)
        if n.state != State::Expanded || n.decided() || n.alias != NONE {
            return;
        }
        let (pn, dn, h) = if n.or {
            let mut pn = INF;
            for &c in &n.children {
                pn = pn.min(self.nodes[c as usize].pn);
            }
            let mut dn = self.dag_sum(&n.children, |c| c.dn);
            if pn == 0 {
                (0, INF, how::TREE)
            } else {
                // a disproof needs every candidate refuted: the inactive ones count 1 each, the moves past the
                // generator's list 1 (they are never taken as refuted)
                dn += (n.cands.len() - n.children.len()) as u64 + 1;
                (pn.min(self.virtual_pn(i)), dn.min(INF as u64 - 1) as u32, how::OPEN)
            }
        } else if !n.replies_done {
            if n.pass == NONE {
                return;
            }
            // (none of these is 0 or INF: only the children's proofs below, or the reply stage, decide the node)
            let p = &self.nodes[n.pass as usize];
            let (pn, dn) = if p.pn == 0 {
                // the replay stage is pending
                (self.o.replay_price().clamp(1, INF - 1), n.dn.max(1))
            } else if p.dn == 0 {
                // the pass position is lost for real: the reply stage (see `pick`) will find the defender's win
                (self.o.wd_pn.clamp(1, INF - 1), 1)
            } else if pass_dead(p) || self.pass_spent(n.pass) {
                // no pass proof to come: parked, until the forced reply stage (see `pick`) makes every open reply
                // explicit
                (self.o.park_price().clamp(1, INF - 1), 1)
            } else {
                let k = self.pass_order(n.pass);
                let cost = Self::scaled(self.o.pass_cost, self.o.pass_growth, k.saturating_sub(1));
                ((p.pn as u64).saturating_add(cost).min(INF as u64 - 1) as u32, p.dn)
            };
            debug_assert!(pn > 0 && pn < INF && dn > 0);
            (pn, dn, how::OPEN)
        } else {
            let (mut dn, mut dead) = (INF, false);
            for &c in &n.children {
                let c = &self.nodes[c as usize];
                dn = dn.min(c.dn);
                dead |= c.pn >= INF;
            }
            let pn = self.dag_sum(&n.children, |c| c.pn);
            // a proof needs every reply class accounted for: proven at expansion or an explicit child (a
            // damaged file, or children not all added yet, must not prove the node)
            let complete = n.n_cheap as usize + n.children.len() == n.n_replies as usize;
            if pn == 0 && complete {
                (0, INF, how::TREE)
            } else if dn == 0 {
                (INF, 0, how::DISPROVED)
            } else if dead || pn == 0 {
                // a reply this tree cannot prove (its candidates ran out): the node cannot be proven here either,
                // so its other replies are not worth work (INF: `pick` skips it)
                (INF, dn, how::OPEN)
            } else {
                (pn.min(INF as u64 - 1) as u32, dn, how::OPEN)
            }
        };
        let n = &mut self.nodes[i as usize];
        n.pn = pn;
        n.dn = dn;
        n.how = h;
    }

    /// Recomputes node `i` and its ancestors; tree proofs found on the way are written to the table. With
    /// `--dag` the aliases of every node on the way take its numbers, and their ancestors are recomputed too.
    fn backup(&mut self, i: u32, tt: &Table) {
        if self.dag.is_none() {
            return self.backup_line(i, tt);
        }
        let mut work = vec![i];
        while let Some(mut j) = work.pop() {
            loop {
                let was = (self.nodes[j as usize].pn, self.nodes[j as usize].dn);
                self.backup_one(j, tt);
                let now = (self.nodes[j as usize].pn, self.nodes[j as usize].dn);
                if let Some(al) = self.dag.as_ref().unwrap().aliases.get(&j).cloned() {
                    for a in al {
                        if self.dag_mirror(a) || was != now {
                            let p = self.nodes[a as usize].parent;
                            if p != NONE {
                                work.push(p);
                            }
                        }
                    }
                }
                let p = self.nodes[j as usize].parent;
                if p == NONE {
                    break;
                }
                j = p;
            }
        }
    }

    /// One node of a backup: recomputed, and its tree proof (if it has just been found) written to the table.
    fn backup_one(&mut self, i: u32, tt: &Table) {
        let was = self.nodes[i as usize].pn;
        self.recompute(i);
        let n = &self.nodes[i as usize];
        if n.pn == 0 && was != 0 && n.how == how::TREE {
            let best = if n.or { n.children.iter().map(|&c| &self.nodes[c as usize]).find(|c| c.pn == 0).map_or(NOMOVE, |c| c.mv) } else { NOMOVE };
            put_proof(tt, &self.position(i), self.attacker, best);
        }
    }

    /// `backup` along the tree line only (no aliases).
    fn backup_line(&mut self, mut i: u32, tt: &Table) {
        loop {
            let was = self.nodes[i as usize].pn;
            self.recompute(i);
            let n = &self.nodes[i as usize];
            if n.pn == 0 && was != 0 && n.how == how::TREE {
                let best = if n.or { n.children.iter().map(|&c| &self.nodes[c as usize]).find(|c| c.pn == 0).map_or(NOMOVE, |c| c.mv) } else { NOMOVE };
                put_proof(tt, &self.position(i), self.attacker, best);
            }
            let p = self.nodes[i as usize].parent;
            if p == NONE {
                break;
            }
            i = p;
        }
    }

    /// Recomputes every expanded node bottom-up (after loading, or a change of options).
    pub fn recompute_all(&mut self) {
        for i in (0..self.nodes.len() as u32).rev() {
            if self.nodes[i as usize].state == State::Expanded && self.nodes[i as usize].how == how::TREE {
                // re-derive tree proofs from the children (a stale flag must not survive a reload)
                let n = &mut self.nodes[i as usize];
                n.pn = 1;
                n.dn = 1;
                n.how = how::OPEN;
            }
            self.recompute(i);
        }
    }

    /// The table's verdict on `pos`: a proof, or a real disproof (every width), else None.
    fn table_verdict(&self, tt: &Table, pos: &Position) -> Option<bool> {
        match tt.get(table_key(pos, self.attacker)) {
            Some(e) if e.pn == 0 => Some(true),
            Some(e) if e.dn == 0 && e.width == ANYW => Some(false),
            _ => None,
        }
    }

    /// Closes the first open node on the line from the root to `i` that the table has decided since the tree last
    /// looked (a transposition proven by a job or the tree elsewhere, or a forced win of the defender), so whole
    /// subtrees close without work. True if it closed one (the work picked at `i` may then be stale).
    fn close_from_table(&mut self, i: u32, tt: &Table) -> bool {
        let mut ids = Vec::new();
        let mut j = i;
        while j != NONE {
            ids.push(j);
            j = self.nodes[j as usize].parent;
        }
        ids.reverse();
        let mut p = self.root.clone();
        for (k, &j) in ids.iter().enumerate() {
            if k > 0 {
                let m = self.nodes[j as usize].mv;
                if m == PASS { flip_side(&mut p) } else { p.make(m as usize) }
            }
            if self.nodes[j as usize].decided() {
                return false;
            }
            let Some(v) = self.table_verdict(tt, &p) else { continue };
            let n = &mut self.nodes[j as usize];
            if v {
                n.pn = 0;
                n.dn = INF;
                n.how = how::TABLE;
            } else {
                n.pn = INF;
                n.dn = 0;
                n.how = how::DISPROVED;
            }
            n.wd = false;
            if n.state == State::Fresh {
                n.state = State::Leaf;
            }
            self.backup(j, tt);
            return true;
        }
        false
    }

    /// `close_from_table` for every open node at once (after a resume has loaded its seeds): a seeded proof of a
    /// position deep in the tree, off the line the search picks next (a hedge: another Player 1 move at a node the
    /// tree already expanded), would otherwise never be read, since the search only checks the line to the node it
    /// picks (3 Dec: resumes seeded with a proven hedge kept working on their old line). A node is closed as
    /// `close_from_table` closes it (the table's proof or real disproof of its position); an expanded attacker node is
    /// also closed when the table proves one of its candidates that is not a child yet (the hedge's move had not been
    /// activated: K10 K14 K12 H12's M10 was candidate 7 of 24 and became a child only after 895 s), with that move's
    /// proof written for the node. Nodes below a decided node are skipped (nothing the search reaches). The tree's
    /// numbers are then recomputed bottom-up and the tree proofs that result are written to the table. Aliases
    /// (`--dag`) follow their owners. Returns (nodes closed by a proof, nodes closed by a disproof).
    pub fn close_all_from_table(&mut self, tt: &Table) -> (usize, usize) {
        let (mut won, mut lost) = (0, 0);
        // under[j]: an ancestor of j is decided (parents come before their children: `add_child`, `from_text`)
        let mut under = vec![false; self.nodes.len()];
        for j in 0..self.nodes.len() as u32 {
            let p = self.nodes[j as usize].parent;
            if p != NONE {
                under[j as usize] = under[p as usize] || self.nodes[p as usize].decided();
            }
            let n = &self.nodes[j as usize];
            if under[j as usize] || n.decided() || n.alias != NONE {
                continue;
            }
            let pos = self.position(j);
            let verdict = match self.table_verdict(tt, &pos) {
                Some(v) => Some(v),
                None if n.or && n.state == State::Expanded => {
                    // a proven candidate that is not a child yet (children are the first candidates, in order)
                    let rest = n.cands.get(n.children.len()..).unwrap_or(&[]);
                    let best = rest.iter().copied().find(|&m| {
                        let mut q = pos.clone();
                        q.make(m as usize);
                        self.table_verdict(tt, &q) == Some(true)
                    });
                    best.map(|m| {
                        put_proof(tt, &pos, self.attacker, m);
                        true
                    })
                }
                None => None,
            };
            let Some(v) = verdict else { continue };
            let n = &mut self.nodes[j as usize];
            if v {
                n.pn = 0;
                n.dn = INF;
                n.how = how::TABLE;
                won += 1;
            } else {
                n.pn = INF;
                n.dn = 0;
                n.how = how::DISPROVED;
                lost += 1;
            }
            n.wd = false;
            if n.state == State::Fresh {
                n.state = State::Leaf;
            }
        }
        if won + lost > 0 {
            self.recompute_all();
            if let Some(d) = self.dag.as_ref() {
                // aliases take their owners' new numbers
                let owners: Vec<u32> = d.aliases.keys().copied().collect();
                for o in owners {
                    self.backup(o, tt);
                }
            }
            self.put_tree_proofs(tt);
        }
        (won, lost)
    }

    /// Writes the tree proofs (proven through children) at and below proven node `j` to the table where it lacks
    /// them: after the table evicted them, or on a resume without the proofs file. Returns how many it wrote.
    pub fn put_tree_proofs_below(&self, j: u32, tt: &Table) -> usize {
        let n = &self.nodes[j as usize];
        if n.pn != 0 || n.how != how::TREE {
            return 0;
        }
        let kids: Vec<u32> = if n.or { n.children.iter().copied().find(|&c| self.nodes[c as usize].pn == 0).into_iter().collect() } else { n.children.clone() };
        let mut k = 0;
        for c in kids {
            k += self.put_tree_proofs_below(c, tt);
        }
        let pos = self.position(j);
        if self.table_verdict(tt, &pos) != Some(true) {
            let best = if n.or { n.children.iter().map(|&c| &self.nodes[c as usize]).find(|c| c.pn == 0).map_or(NOMOVE, |c| c.mv) } else { NOMOVE };
            put_proof(tt, &pos, self.attacker, best);
            k += 1;
        }
        k
    }

    /// Writes every tree proof in the tree to the table where it lacks it (after a resume). Returns how many.
    pub fn put_tree_proofs(&self, tt: &Table) -> usize {
        let mut k = 0;
        for (i, n) in self.nodes.iter().enumerate() {
            if n.pn != 0 || n.how != how::TREE {
                continue;
            }
            let pos = self.position(i as u32);
            if self.table_verdict(tt, &pos) != Some(true) {
                let best = if n.or { n.children.iter().map(|&c| &self.nodes[c as usize]).find(|c| c.pn == 0).map_or(NOMOVE, |c| c.mv) } else { NOMOVE };
                put_proof(tt, &pos, self.attacker, best);
                k += 1;
            }
        }
        k
    }

    /// The most-proving node below `i` that no worker holds, and what to do there.
    fn pick(&self, i: u32) -> Option<(u32, Act)> {
        let n = &self.nodes[i as usize];
        if n.alias != NONE {
            // `--dag`: the position is searched at its owner
            return self.pick(n.alias);
        }
        // (proof number INF: unprovable in this tree as it stands)
        if n.decided() || n.busy || n.pn >= INF {
            return None;
        }
        match n.state {
            State::Fresh => Some((i, Act::Eval)),
            State::Leaf => {
                if n.mv == PASS {
                    // a spent pass child gets no more work (its AND node goes to the reply stage instead); one of an
                    // order above `pass_expand_order` is only evaluated again (the budget doubles), never expanded
                    if self.pass_spent(i) {
                        return None;
                    }
                    if self.pass_order(i) > self.o.pass_expand_order {
                        return Some((i, Act::Eval));
                    }
                }
                Some((i, if n.wd || n.jobs >= self.o.expand_after { if n.or { Act::ExpandOr } else { Act::ExpandAnd } } else { Act::Eval }))
            }
            State::Expanded => {
                if !n.or && !n.replies_done {
                    let p = &self.nodes[n.pass as usize];
                    // the pass proof is in (replay it), or will never come (every reply becomes explicit: the forced
                    // reply stage)
                    if p.pn == 0 || pass_dead(p) || self.pass_spent(n.pass) {
                        return Some((i, Act::Replay));
                    }
                    return self.pick(n.pass);
                }
                // (key, tie-break, child; NONE: the next candidate)
                let mut order: Vec<(u32, u32, u32)> = Vec::with_capacity(n.children.len() + 1);
                for &c in &n.children {
                    let cn = &self.nodes[c as usize];
                    if cn.decided() {
                        continue;
                    }
                    order.push(if n.or { (cn.pn, INF - cn.dn, c) } else { (cn.dn, INF - cn.pn, c) });
                }
                if n.or {
                    let v = self.virtual_pn(i);
                    if v < INF {
                        order.push((v, INF, NONE));
                    }
                }
                order.sort_unstable();
                // a child ranked above the next candidate but held by other workers: the next candidate is then
                // not taken (idle workers would otherwise widen every OR node they pass), only worse children
                let mut held_better = false;
                for (_, _, c) in order {
                    if c == NONE {
                        if held_better {
                            continue;
                        }
                        return Some((i, if n.children.len() < n.cands.len() { Act::Activate } else { Act::Widen }));
                    }
                    if let Some(x) = self.pick(c) {
                        return Some(x);
                    }
                    held_better = true;
                }
                None
            }
        }
    }

    /// The most-proving line from the root (ignoring which nodes workers hold), with each node's numbers.
    pub fn most_proving(&self) -> Vec<u32> {
        let mut out = vec![0u32];
        let mut i = 0u32;
        loop {
            let n = &self.nodes[i as usize];
            if n.decided() || n.state != State::Expanded {
                break;
            }
            let next = if !n.or && !n.replies_done {
                Some(n.pass)
            } else if n.or {
                n.children.iter().copied().filter(|&c| !self.nodes[c as usize].decided()).min_by_key(|&c| (self.nodes[c as usize].pn, INF - self.nodes[c as usize].dn))
            } else {
                n.children.iter().copied().filter(|&c| !self.nodes[c as usize].decided()).min_by_key(|&c| (self.nodes[c as usize].dn, INF - self.nodes[c as usize].pn))
            };
            let Some(c) = next else { break };
            out.push(c);
            i = c;
            if self.nodes[i as usize].alias != NONE {
                // `--dag`: on through the owner
                i = self.nodes[i as usize].alias;
                out.push(i);
            }
        }
        out
    }

    /// Takes the next piece of work: the node is marked busy and its job's input copied out. None: nothing
    /// available now (every open leaf held by another worker, or the root decided).
    pub fn take_work(&mut self, tt: &Table) -> Option<(u32, Act, Input)> {
        loop {
            let (i, act) = self.pick(0)?;
            if self.close_from_table(i, tt) {
                continue;
            }
            if act == Act::Activate {
                let n = &self.nodes[i as usize];
                let m = n.cands[n.children.len()];
                let mut q = self.position(i);
                q.make(m as usize);
                let p = prior(tt, &q, self.attacker, self.width());
                let c = self.add_child(i, m, p);
                self.backup(c, tt);
                continue;
            }
            let input = match act {
                Act::Eval => {
                    let n = &self.nodes[i as usize];
                    // AND leaves get the smaller budget; pass children are OR nodes
                    let base = if n.or { self.o.job_nodes } else { self.o.and_budget() };
                    let budget = base << n.jobs.min(self.o.max_doublings).min(20);
                    let sibs = if n.jobs == 0 { self.sibling_templates(i) } else { Vec::new() };
                    Input::Eval { pos: self.position(i), budget, sibs }
                }
                Act::ExpandOr => Input::Gen { pos: self.position(i), width: self.o.or_cands },
                Act::Widen => {
                    let w = (self.nodes[i as usize].gen_width as usize * 2).max(self.o.or_cands).min(400);
                    Input::Gen { pos: self.position(i), width: w }
                }
                Act::ExpandAnd => Input::And { pos: self.position(i), force: false, repro: false },
                Act::Replay => {
                    // the table may have evicted the pass proof (or parts of it) since the pass child was proven
                    let p = self.nodes[i as usize].pass;
                    let repro = self.nodes[p as usize].pn == 0;
                    if repro {
                        self.put_tree_proofs_below(p, tt);
                    }
                    Input::And { pos: self.position(i), force: true, repro }
                }
                Act::Activate | Act::Push | Act::Twin => unreachable!(),
            };
            if act == Act::Widen {
                self.nodes[i as usize].gen_busy = true;
            } else {
                self.nodes[i as usize].busy = true;
            }
            return Some((i, act, input));
        }
    }

    /// How many more pieces of work `take_work` could hand out now, at most `cap` (`--par-stats`): picks with each
    /// pick held in turn, then released (no table lookups, so a little optimistic).
    pub fn slack(&mut self, cap: usize) -> usize {
        let mut held: Vec<(u32, bool)> = Vec::new();
        while held.len() < cap {
            let Some((i, act)) = self.pick(0) else { break };
            let n = &mut self.nodes[i as usize];
            let g = matches!(act, Act::Activate | Act::Widen);
            if g {
                n.gen_busy = true;
            } else {
                n.busy = true;
            }
            held.push((i, g));
        }
        let k = held.len();
        for (i, g) in held {
            if g {
                self.nodes[i as usize].gen_busy = false;
            } else {
                self.nodes[i as usize].busy = false;
            }
        }
        k
    }

    /// Positions of the proven siblings nearest node `i` (a reply of an expanded AND node), for replay.
    fn sibling_templates(&self, i: u32) -> Vec<Position> {
        let n = &self.nodes[i as usize];
        if self.o.sib_replays == 0 || n.parent == NONE || n.mv == PASS {
            return Vec::new();
        }
        let p = &self.nodes[n.parent as usize];
        if p.or {
            return Vec::new();
        }
        let mut s: Vec<(i32, u32)> = p
            .children
            .iter()
            .copied()
            .filter(|&c| c != i && self.nodes[c as usize].pn == 0 && self.nodes[c as usize].how != how::IMMEDIATE)
            .map(|c| (cheb(self.nodes[c as usize].mv as usize, n.mv as usize), c))
            .collect();
        s.sort_unstable();
        s.into_iter().take(self.o.sib_replays).map(|(_, c)| self.position(c)).collect()
    }

    /// After node `i` was proven: its nearest open siblings (replies of the same AND node) that no worker holds,
    /// marked busy, to try `i`'s proof on.
    pub fn push_targets(&mut self, i: u32) -> Option<Input> {
        let n = &self.nodes[i as usize];
        if self.o.sib_replays == 0 || n.pn != 0 || n.parent == NONE || n.mv == PASS || n.how == how::IMMEDIATE {
            return None;
        }
        let p = &self.nodes[n.parent as usize];
        if p.or || !p.replies_done {
            return None;
        }
        let mut s: Vec<(i32, u32)> = p
            .children
            .iter()
            .copied()
            .filter(|&c| c != i && !self.nodes[c as usize].decided() && !self.nodes[c as usize].busy && self.nodes[c as usize].alias == NONE)
            .map(|c| (cheb(self.nodes[c as usize].mv as usize, n.mv as usize), c))
            .collect();
        if s.is_empty() {
            return None;
        }
        s.sort_unstable();
        s.truncate(self.o.sib_replays);
        let targets: Vec<(u32, Position)> = s.iter().map(|&(_, c)| (c, self.position(c))).collect();
        for &(c, _) in &targets {
            self.nodes[c as usize].busy = true;
        }
        Some(Input::Push { tpl: self.position(i), targets })
    }

    /// The twin sweep (`ProveOpts::twin_sweep`): open nodes at most `max_depth` plies below the root, under no
    /// decided ancestor and not held, whose proven twin the table holds and that were not tried with that twin yet
    /// (at most 8), marked busy for one worker to replay (`Input::Twin`).
    pub fn twin_targets(&mut self, d: &Dfpn, tt: &Table, max_depth: usize) -> Option<Input> {
        let att = self.attacker;
        let mut stack: Vec<(u32, usize)> = vec![(0, 0)];
        let mut targets: Vec<(u32, Position)> = Vec::new();
        while let Some((i, dep)) = stack.pop() {
            let n = &self.nodes[i as usize];
            if n.decided() || targets.len() >= 8 {
                continue;
            }
            if dep > 0 && !n.busy {
                let pos = self.position(i);
                if let Some(tw) = crate::twin::find_twins(d, tt, &pos, att, 1, 1).into_iter().next() {
                    if self.twin_tried.insert((i, tw.tpl.canon_key())) {
                        targets.push((i, pos));
                    }
                }
            }
            if dep < max_depth && !n.busy {
                for &c in self.nodes[i as usize].children.iter().rev() {
                    stack.push((c, dep + 1));
                }
                if self.nodes[i as usize].pass != NONE {
                    stack.push((self.nodes[i as usize].pass, dep + 1));
                }
            }
        }
        if targets.is_empty() {
            return None;
        }
        for &(c, _) in &targets {
            self.nodes[c as usize].busy = true;
        }
        Some(Input::Twin { targets })
    }

    /// Applies a job's outcome to node `i` and returns the log line.
    pub fn apply(&mut self, i: u32, act: Act, out: Outcome, tt: &Table) -> String {
        let line = self.line(i);
        let kind = self.kind(i);
        let what: String;
        match out {
            Outcome::Interrupted => {
                // release only the hold this work took (a widening holds `gen_busy`; `busy` may be another's)
                let n = &mut self.nodes[i as usize];
                if act == Act::Widen {
                    n.gen_busy = false;
                } else {
                    n.busy = false;
                }
                return format!("{act:?} {kind} [{line}]: interrupted");
            }
            Outcome::Eval { r: None, calls, secs, interrupted: true, .. } => {
                // a job cut off by the stop flag: its numbers say little (and its root may have no table entry), so
                // the leaf keeps its state and numbers
                self.calls += calls;
                self.secs += secs;
                let n = &mut self.nodes[i as usize];
                n.busy = false;
                n.calls += calls;
                n.secs += secs;
                return self.log_line(act, kind, &line, &format!("interrupted, {calls} MID calls, {secs:.1} s"));
            }
            Outcome::Eval { r, pn, dn, universal, how: h, calls, secs, interrupted } => {
                self.calls += calls;
                self.secs += secs;
                if !interrupted {
                    self.jobs += 1;
                }
                let wd_price = self.wd_price(i);
                let n = &mut self.nodes[i as usize];
                n.busy = false;
                n.calls += calls;
                n.secs += secs;
                if !interrupted {
                    n.jobs += 1;
                }
                n.state = State::Leaf;
                match r {
                    Some(true) => {
                        n.pn = 0;
                        n.dn = INF;
                        n.how = h;
                        what = format!("proven ({})", how::name(h));
                    }
                    Some(false) if universal => {
                        n.pn = INF;
                        n.dn = 0;
                        n.how = how::DISPROVED;
                        what = "disproved (the defender wins by force)".to_string();
                    }
                    Some(false) => {
                        n.wd = true;
                        n.pn = wd_price;
                        n.dn = 1;
                        what = "disproved within the width".to_string();
                    }
                    None => {
                        n.wd = false;
                        n.pn = pn.clamp(1, INF - 1);
                        n.dn = dn.clamp(1, INF - 1);
                        if n.init_pn == 0 && !interrupted {
                            n.init_pn = n.pn;
                        }
                        what = format!("open pn {} dn {}{}", num(n.pn), num(n.dn), if interrupted { " (interrupted)" } else { "" });
                    }
                }
                let what = format!("{what}, {calls} MID calls, {secs:.1} s");
                self.backup(i, tt);
                return self.log_line(act, kind, &line, &what);
            }
            Outcome::Cands { cands, width, secs } => {
                self.secs += secs;
                let pos = self.position(i);
                let mut keys: Vec<u64> = self.nodes[i as usize]
                    .cands
                    .iter()
                    .map(|&m| {
                        let mut q = pos.clone();
                        q.make(m as usize);
                        q.tkey()
                    })
                    .collect();
                let mut added = 0;
                for m in cands.iter().copied() {
                    let mut q = pos.clone();
                    q.make(m as usize);
                    let k = q.tkey();
                    if !keys.contains(&k) {
                        keys.push(k);
                        self.nodes[i as usize].cands.push(m);
                        added += 1;
                    }
                }
                let n = &mut self.nodes[i as usize];
                // release only the hold this work took: a widening holds `gen_busy`, and `busy` may be a sibling
                // push's hold on this node
                if act == Act::Widen {
                    n.gen_busy = false;
                } else {
                    n.busy = false;
                }
                n.gen_width = width.min(u16::MAX as usize) as u16;
                // the candidates are used up when a wider list adds nothing, or (`short_lists_end`) when the
                // generator gave fewer moves than asked for: in the logs of the four trees of 30 November and the H12
                // demo, none of the 3,994 widenings that started from a list shorter than the requested width added
                // a move (the earlier count was 1,749 of 1,749); a full list is extended by a wider one (87 of 111
                // widenings added)
                n.exhausted = (act == Act::Widen && added == 0) || (self.o.short_lists_end && cands.len() < width);
                if act == Act::ExpandOr {
                    // expanded: its numbers (and liveness) come from its children from now on
                    n.state = State::Expanded;
                    n.wd = false;
                    let k = self.o.or_start.max(1).min(self.nodes[i as usize].cands.len());
                    for j in 0..k {
                        let m = self.nodes[i as usize].cands[j];
                        let mut q = pos.clone();
                        q.make(m as usize);
                        let p = prior(tt, &q, self.attacker, self.width());
                        self.add_child(i, m, p);
                    }
                }
                let n = &self.nodes[i as usize];
                what = format!(
                    "{} candidates (+{added}, width {width}{}): {}",
                    n.cands.len(),
                    if n.exhausted { ", no more" } else { "" },
                    n.cands.iter().take(12).map(|&m| mv_name(m)).collect::<Vec<_>>().join(" ")
                );
                self.backup(i, tt);
            }
            Outcome::Pass { prior: p } => {
                let n = &mut self.nodes[i as usize];
                n.busy = false;
                n.state = State::Expanded;
                n.wd = false;
                n.replies_done = false;
                let c = self.add_child(i, PASS, p);
                self.backup(c, tt);
                self.backup(i, tt);
                what = format!("pass child made ({p:?})");
            }
            Outcome::Replies { replies, n: nr, cheap, disproved, tpl_ok, calls, secs } => {
                self.calls += calls;
                self.secs += secs;
                let nopen = replies.len();
                {
                    let n = &mut self.nodes[i as usize];
                    n.busy = false;
                    n.calls += calls;
                    n.secs += secs;
                    n.state = State::Expanded;
                    n.wd = false;
                    n.n_replies = nr;
                    n.n_cheap = cheap;
                    if disproved {
                        n.pn = INF;
                        n.dn = 0;
                        n.how = how::DISPROVED;
                    }
                }
                if !disproved {
                    // every open reply becomes a child before the node counts as expanded: recomputed over only
                    // some of them, a prefix of proven replies would prove the node
                    for (m, p) in replies {
                        self.add_child(i, m, p);
                    }
                }
                self.nodes[i as usize].replies_done = true;
                self.backup(i, tt);
                let n = &self.nodes[i as usize];
                let shown: Vec<String> = n.children.iter().take(16).map(|&c| mv_name(self.nodes[c as usize].mv)).collect();
                what = if disproved {
                    "a reply wins for the defender at once (real disproof)".to_string()
                } else {
                    format!(
                        "{nr} replies, {cheap} proven at expansion{}, {nopen} explicit: {}{}; {calls} MID calls, {secs:.1} s",
                        if tpl_ok { "" } else { " (no pass proof in the table)" },
                        shown.join(" "),
                        if nopen > 16 { " ..." } else { "" }
                    )
                };
            }
            Outcome::Push { proven, tried, calls, secs } => {
                self.calls += calls;
                self.secs += secs;
                for &c in &tried {
                    self.nodes[c as usize].busy = false;
                }
                for &c in &proven {
                    let n = &mut self.nodes[c as usize];
                    if !n.decided() {
                        n.pn = 0;
                        n.dn = INF;
                        n.how = how::REPLAY;
                        n.wd = false;
                        if n.state == State::Fresh {
                            n.state = State::Leaf;
                        }
                    }
                }
                for &c in &tried {
                    self.backup(c, tt);
                }
                what = format!(
                    "sibling replays: {}/{} proven{}; {calls} MID calls, {secs:.1} s",
                    proven.len(),
                    tried.len(),
                    if proven.is_empty() { String::new() } else { format!(" ({})", proven.iter().map(|&c| mv_name(self.nodes[c as usize].mv)).collect::<Vec<_>>().join(" ")) }
                );
            }
        }
        self.log_line(act, kind, &line, &what)
    }

    fn log_line(&self, act: Act, kind: &str, line: &str, what: &str) -> String {
        let r = &self.nodes[0];
        format!("{act:?} {kind} [{line}]: {what}; root pn {} dn {}; {} nodes", num(r.pn), num(r.dn), self.nodes.len())
    }

    /// The node at the end of `line` (moves from the root as `line` prints them, "pass" for a pass).
    pub fn find(&self, line: &str) -> Option<u32> {
        let mut i = 0u32;
        for w in line.split(' ').filter(|x| !x.is_empty()) {
            let n = &self.nodes[i as usize];
            i = if w == "pass" {
                (n.pass != NONE).then_some(n.pass)?
            } else {
                let m = parse_cell(w)? as u16;
                n.children.iter().copied().find(|&c| self.nodes[c as usize].mv == m)?
            };
        }
        Some(i)
    }

    /// Counts: (nodes, proven, open leaves that matter (`open_leaves`), expanded open nodes, busy)
    pub fn counts(&self) -> (usize, usize, usize, usize, usize) {
        let mut c = (self.nodes.len(), 0, self.open_leaves().len(), 0, 0);
        for n in &self.nodes {
            if n.pn == 0 {
                c.1 += 1;
            } else if n.state == State::Expanded {
                c.3 += 1;
            }
            if n.busy {
                c.4 += 1;
            }
        }
        c
    }

    /// Open leaves that matter: below no decided or unprovable (proof number INF) ancestor, best (lowest proof
    /// number) first.
    pub fn open_leaves(&self) -> Vec<u32> {
        let mut out = Vec::new();
        let mut stack = vec![0u32];
        while let Some(i) = stack.pop() {
            let n = &self.nodes[i as usize];
            if n.decided() || n.pn >= INF {
                continue;
            }
            if n.state != State::Expanded {
                out.push(i);
                continue;
            }
            if !n.or && !n.replies_done {
                stack.push(n.pass);
            } else {
                stack.extend(n.children.iter().copied());
            }
        }
        out.sort_by_key(|&i| (self.nodes[i as usize].pn, i));
        out
    }

    /// The tree as indented text, `depth` levels deep (open children first, at most `per` per node).
    pub fn show(&self, depth: usize, per: usize) -> Vec<String> {
        let mut out = Vec::new();
        self.show_node(0, 0, depth, per, &mut out);
        out
    }

    fn show_node(&self, i: u32, d: usize, depth: usize, per: usize, out: &mut Vec<String>) {
        let n = &self.nodes[i as usize];
        let mut s = format!("{}{} {} pn {} dn {} [{}", "  ".repeat(d), mv_name(n.mv), self.kind(i), num(n.pn), num(n.dn), how::name(n.how));
        if n.jobs > 0 {
            s += &format!(", {} jobs, {} calls", n.jobs, n.calls);
        }
        if n.wd {
            s += ", disproved within the width";
        }
        if n.state == State::Expanded {
            if n.or {
                s += &format!(", {}/{} candidates", n.children.len(), n.cands.len());
            } else if n.replies_done {
                s += &format!(", {} replies, {} proven at expansion, {} explicit", n.n_replies, n.n_cheap, n.children.len());
            } else {
                s += ", waiting for its pass proof";
            }
        }
        s += "]";
        out.push(s);
        if d >= depth || n.state != State::Expanded {
            return;
        }
        let mut kids: Vec<u32> = n.children.clone();
        if n.pass != NONE {
            kids.insert(0, n.pass);
        }
        kids.sort_by_key(|&c| (self.nodes[c as usize].pn == 0, if n.or { self.nodes[c as usize].pn } else { self.nodes[c as usize].dn }));
        let total = kids.len();
        for &c in kids.iter().take(per) {
            self.show_node(c, d + 1, depth, per, out);
        }
        if total > per {
            out.push(format!("{}... {} more", "  ".repeat(d + 1), total - per));
        }
    }

    /// The summary for the Research page: root status, sizes, the most-proving line, open leaves.
    pub fn summary_json(&self, date: &str, extra: &str) -> String {
        let (nn, np, nl, ne, _) = self.counts();
        let r = &self.nodes[0];
        let esc = |s: &str| s.replace('\\', "\\\\").replace('"', "\\\"");
        let mpl: Vec<String> = self
            .most_proving()
            .iter()
            .map(|&i| {
                let n = &self.nodes[i as usize];
                format!("{{\"move\":\"{}\",\"kind\":\"{}\",\"pn\":{},\"dn\":{}}}", mv_name(n.mv), self.kind(i), n.pn, n.dn)
            })
            .collect();
        let root_kids: Vec<String> = {
            let mut k: Vec<u32> = r.children.clone();
            if r.pass != NONE {
                k.insert(0, r.pass);
            }
            k.iter()
                .map(|&c| {
                    let n = &self.nodes[c as usize];
                    format!("{{\"move\":\"{}\",\"pn\":{},\"dn\":{},\"how\":\"{}\",\"jobs\":{},\"calls\":{}}}", mv_name(n.mv), n.pn, n.dn, how::name(n.how), n.jobs, n.calls)
                })
                .collect()
        };
        let leaves: Vec<String> = self
            .open_leaves()
            .iter()
            .take(60)
            .map(|&i| {
                let n = &self.nodes[i as usize];
                format!(
                    "{{\"line\":\"{}\",\"kind\":\"{}\",\"state\":\"{:?}\",\"pn\":{},\"dn\":{},\"jobs\":{},\"calls\":{},\"wd\":{}}}",
                    esc(&self.line(i)),
                    self.kind(i),
                    n.state,
                    n.pn,
                    n.dn,
                    n.jobs,
                    n.calls,
                    n.wd
                )
            })
            .collect();
        let cheap: u64 = self.nodes.iter().map(|n| n.n_cheap as u64).sum();
        let replies: u64 = self.nodes.iter().map(|n| n.n_replies as u64).sum();
        format!(
            "{{\"date\":\"{date}\",\"method\":\"job-level proof-number search over df-pn jobs\",\"root\":\"{}\",\"rule\":\"{}\",\"attacker\":{},\"status\":\"{}\",\"rootPn\":{},\"rootDn\":{},\"nodes\":{nn},\"provenNodes\":{np},\"openLeaves\":{nl},\"expanded\":{ne},\"jobs\":{},\"midCalls\":{},\"jobSeconds\":{:.0},\"repliesAtExpansion\":{replies},\"repliesProvenAtExpansion\":{cheap},\"mostProving\":[{}],\"rootChildren\":[{}],\"leaves\":[{}]{extra}}}",
            root_moves_text(&self.root_moves),
            if self.tournament { "tournament" } else { "free" },
            self.attacker,
            self.root_status(),
            r.pn,
            r.dn,
            self.jobs,
            self.calls,
            self.secs,
            mpl.join(","),
            root_kids.join(","),
            leaves.join(",")
        )
    }

    /// The tree as text: a header, then one line per node (ids are line order; parents come first), then `end`.
    pub fn to_text(&self) -> String {
        let mut s = String::new();
        s += FORMAT;
        s += "\n";
        s += &format!("engine {}\n", engine_epoch(&self.o));
        s += &format!("mode {}\n", crate::hygiene::mode_line(self.mode));
        if self.uncertified != 0 {
            s += &format!("uncertified {} {}\n", self.uncertified, crate::dfpn::uncertified_names(self.uncertified));
        }
        s += &format!("root {}\n", root_moves_text(&self.root_moves));
        s += &format!("rule {}\n", if self.tournament { "tournament" } else { "free" });
        s += &format!("attacker {}\n", self.attacker);
        s += &format!("width {}\n", self.width());
        s += &format!("wd_pn {}\n", self.o.wd_pn);
        s += &format!("nodes {}\n", self.nodes.len());
        s += &format!("totals {} {} {}\n", self.jobs, self.calls, self.secs);
        s += &format!("# options {:?}\n", self.o);
        s += "# node: parent move or state pn dn how jobs calls secs init_pn wd gen_width exhausted replies_done n_replies n_cheap cands\n";
        for n in &self.nodes {
            let st = match n.state {
                State::Fresh => "F",
                State::Leaf => "L",
                State::Expanded => "E",
            };
            let cands = if n.cands.is_empty() { "-".to_string() } else { n.cands.iter().map(|&m| m.to_string()).collect::<Vec<_>>().join(",") };
            s += &format!(
                "node {} {} {} {st} {} {} {} {} {} {} {} {} {} {} {} {} {} {cands}\n",
                if n.parent == NONE { "-".to_string() } else { n.parent.to_string() },
                if n.mv == PASS { "pass".to_string() } else if n.mv == NOMOVE { "-".to_string() } else { n.mv.to_string() },
                n.or as u8,
                n.pn,
                n.dn,
                n.how,
                n.jobs,
                n.calls,
                n.secs,
                n.init_pn,
                n.wd as u8,
                n.gen_width,
                n.exhausted as u8,
                n.replies_done as u8,
                n.n_replies,
                n.n_cheap
            );
        }
        s += "end\n";
        s
    }

    /// Reads `to_text` output; `o` are this run's settings (numbers of expanded nodes, of leaves disproved within
    /// the width and the floor of fresh replies are recomputed with them).
    /// Anything inconsistent is refused (see `validate`): another format or engine epoch, a file cut short (no
    /// `end` line, or not as many nodes as its count), unknown lines and out-of-range fields. Tree proofs are not
    /// taken from the file but re-derived from the children (`recompute_all`). Leaves disproved within another
    /// width than this run's are evaluated again.
    pub fn from_text(text: &str, o: TreeOpts) -> Result<Tree, String> {
        check_job_modes(&o)?;
        let mut lines = text.lines();
        let first = lines.next().map(str::trim).unwrap_or("");
        if first != FORMAT {
            return Err(if first.starts_with("pente-ptree") {
                format!("tree file of format \"{first}\"; this engine reads \"{FORMAT}\" (format 1 trees were made before the AND-expansion fix and are not trusted)")
            } else {
                format!("not a proof tree file ({FORMAT})")
            });
        }
        let (mut engine, mut root_moves, mut tournament, mut attacker) = (None, None, None, None);
        let (mut width, mut wd_pn, mut count, mut totals, mut ended) = (None, None, None, None, false);
        let (mut mode, mut uncertified): (Option<u16>, Option<u8>) = (None, None);
        let mut nodes: Vec<Node> = Vec::new();
        for (ln, l) in lines.enumerate() {
            let l = l.trim();
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            let bad = |what: &str| format!("line {}: bad {what}: {l}", ln + 2);
            if ended {
                return Err(bad("line after the end line"));
            }
            let (k, rest) = l.split_once(' ').unwrap_or((l, ""));
            match k {
                "engine" => engine = Some(rest.to_string()),
                // the mode tag (hygiene): one line, a tag this build knows
                "mode" => {
                    if mode.is_some() {
                        return Err(bad("second mode line"));
                    }
                    mode = Some(crate::hygiene::parse_mode_line(rest).ok_or_else(|| bad("mode"))?);
                }
                "uncertified" => {
                    if uncertified.is_some() {
                        return Err(bad("second uncertified line"));
                    }
                    let f = rest.split(' ').next().and_then(|x| x.parse::<u8>().ok()).filter(|&f| f != 0 && f & !crate::dfpn::PROOFS_UNCERTIFIED == 0);
                    uncertified = Some(f.ok_or_else(|| bad("uncertified flags"))?);
                }
                "root" => root_moves = Some(rest.split(' ').filter(|x| !x.is_empty()).map(|x| parse_root_move(x).ok_or_else(|| bad("cell"))).collect::<Result<Vec<_>, _>>()?),
                "rule" => {
                    tournament = Some(match rest {
                        "tournament" => true,
                        "free" => false,
                        _ => return Err(bad("rule")),
                    })
                }
                "attacker" => attacker = Some(rest.parse::<u8>().ok().filter(|&a| a == 1 || a == 2).ok_or_else(|| bad("attacker"))?),
                "width" => width = Some(rest.parse::<u8>().map_err(|_| bad("width"))?),
                "wd_pn" => wd_pn = Some(rest.parse::<u32>().map_err(|_| bad("wd_pn"))?),
                "nodes" => count = Some(rest.parse::<usize>().map_err(|_| bad("node count"))?),
                "totals" => {
                    let f: Vec<&str> = rest.split(' ').collect();
                    if f.len() != 3 {
                        return Err(bad("totals"));
                    }
                    totals = Some((f[0].parse::<u64>().map_err(|_| bad("totals"))?, f[1].parse::<u64>().map_err(|_| bad("totals"))?, f[2].parse::<f64>().map_err(|_| bad("totals"))?));
                }
                "node" => {
                    let f: Vec<&str> = rest.split(' ').collect();
                    if f.len() != 18 {
                        return Err(bad("node"));
                    }
                    let u = |j: usize| f[j].parse::<u64>().map_err(|_| bad("number"));
                    let u32f = |j: usize| f[j].parse::<u32>().map_err(|_| bad("number"));
                    let bit = |j: usize| match f[j] {
                        "0" => Ok(false),
                        "1" => Ok(true),
                        _ => Err(bad("flag")),
                    };
                    let parent = if f[0] == "-" { NONE } else { u32f(0)? };
                    let mv = match f[1] {
                        "pass" => PASS,
                        "-" => NOMOVE,
                        x => x.parse::<u16>().ok().filter(|&m| (m as usize) < SIZE).ok_or_else(|| bad("move"))?,
                    };
                    let mut n = Node::new(parent, mv, bit(2)?);
                    n.state = match f[3] {
                        "F" => State::Fresh,
                        "L" => State::Leaf,
                        "E" => State::Expanded,
                        _ => return Err(bad("state")),
                    };
                    n.pn = u32f(4)?;
                    n.dn = u32f(5)?;
                    n.how = f[6].parse::<u8>().ok().filter(|&h| h <= how::DISPROVED).ok_or_else(|| bad("how"))?;
                    n.jobs = u32f(7)?;
                    n.calls = u(8)?;
                    n.secs = f[9].parse().map_err(|_| bad("seconds"))?;
                    n.init_pn = u32f(10)?;
                    n.wd = bit(11)?;
                    n.gen_width = f[12].parse::<u16>().map_err(|_| bad("number"))?;
                    n.exhausted = bit(13)?;
                    n.replies_done = bit(14)?;
                    n.n_replies = u32f(15)?;
                    n.n_cheap = u32f(16)?;
                    if f[17] != "-" {
                        n.cands = f[17].split(',').map(|x| x.parse::<u16>().ok().filter(|&m| (m as usize) < SIZE).ok_or_else(|| bad("candidate"))).collect::<Result<_, _>>()?;
                    }
                    let id = nodes.len() as u32;
                    if parent != NONE {
                        if parent >= id {
                            return Err(bad("parent (must come first)"));
                        }
                        if mv == PASS {
                            if nodes[parent as usize].pass != NONE {
                                return Err(bad("second pass child"));
                            }
                            nodes[parent as usize].pass = id;
                        } else {
                            nodes[parent as usize].children.push(id);
                        }
                    } else if id != 0 {
                        return Err(bad("second root"));
                    }
                    nodes.push(n);
                }
                "end" if rest.is_empty() => ended = true,
                _ => return Err(bad("line (unknown key)")),
            }
        }
        if !ended {
            return Err("the tree file is cut short (no end line)".to_string());
        }
        let (Some(eng), Some(rm), Some(tour), Some(att), Some(w), Some(_), Some(cnt), Some(tot)) = (engine, root_moves, tournament, attacker, width, wd_pn, count, totals) else {
            return Err("missing header line (engine, root, rule, attacker, width, wd_pn, nodes or totals)".to_string());
        };
        let want = engine_epoch(&o);
        if eng != want {
            return Err(format!("the tree was made by engine epoch \"{eng}\", this is \"{want}\": its proofs are not trusted"));
        }
        if cnt != nodes.len() || nodes.is_empty() {
            return Err(format!("the tree file says {cnt} nodes but has {}", nodes.len()));
        }
        let mut t = Tree::new(&rm, tour, att, o)?;
        t.nodes = nodes;
        (t.jobs, t.calls, t.secs) = tot;
        // the file's mode; what this tree saves until the caller decides (dfpn-tree's resume gate): conservative,
        // an untagged file counts as an untagged input; the file's key family is not this run's (`hygiene::Admit`)
        t.file_mode = mode;
        t.mode |= mode.map_or(crate::hygiene::UNTAGGED_INPUT, |m| m & crate::hygiene::ASSUMED & !crate::hygiene::LATTICE_KEYS);
        t.uncertified = uncertified.unwrap_or(0);
        t.validate()?;
        if w != t.width() {
            // disproofs within another width say nothing about this one: evaluate those leaves again
            for n in t.nodes.iter_mut().filter(|n| n.wd) {
                n.wd = false;
                n.state = State::Fresh;
                n.pn = 1;
                n.dn = 1;
            }
        }
        // the prices derived from the tree's shape with this run's settings (whatever the file's `wd_pn` was): a leaf
        // disproved within the width costs `wd_price`, and a reply with no result of its own yet at least `reply_pn`
        // (as `add_child` sets them; files of earlier builds had neither)
        for i in 0..t.nodes.len() {
            let n = &t.nodes[i];
            if n.decided() {
                continue;
            }
            if n.wd {
                t.nodes[i].pn = t.wd_price(i as u32);
            } else if n.state == State::Fresh && n.mv != PASS && n.parent != NONE && !t.nodes[n.parent as usize].or {
                let f = t.reply_floor();
                let n = &mut t.nodes[i];
                n.pn = n.pn.max(f);
            }
        }
        t.recompute_all();
        Ok(t)
    }

    /// The structural checks of a loaded tree: decided numbers match how the node was decided (a proof through
    /// children only on an expanded node), OR and AND levels alternate (a pass child is an OR node under an AND
    /// node), every move is legal where it is played, OR children follow the candidate list, an AND node waiting
    /// for its pass proof has a pass child, and an expanded AND node's replies add up (proven at expansion plus
    /// explicit children: a file that lost child lines must not prove the node).
    pub fn validate(&self) -> Result<(), String> {
        let r = &self.nodes[0];
        if r.parent != NONE || r.mv != NOMOVE || r.or != (self.root.to_move == self.attacker) {
            return Err("node 0 is not the root (or has the wrong side to move)".to_string());
        }
        for (i, n) in self.nodes.iter().enumerate() {
            let at = |what: &str| format!("node {i} [{}]: {what}", self.line(i as u32));
            if n.pn > INF || n.dn > INF {
                return Err(at("numbers out of range"));
            }
            if n.pn == 0 && n.dn == 0 {
                return Err(at("both proven and disproved"));
            }
            if (n.pn == 0) != (how::JOB..=how::IMMEDIATE).contains(&n.how) {
                return Err(at("its proof number does not match how it was decided"));
            }
            if (n.dn == 0) != (n.how == how::DISPROVED) {
                return Err(at("its disproof number does not match how it was decided"));
            }
            if n.how == how::TREE && n.state != State::Expanded {
                return Err(at("proven through children but not expanded"));
            }
            if n.wd && n.state != State::Leaf {
                return Err(at("disproved within the width but not a leaf"));
            }
            if n.state != State::Expanded && (!n.children.is_empty() || n.pass != NONE) {
                return Err(at("children under a node that is not expanded"));
            }
            if i > 0 {
                let p = &self.nodes[n.parent as usize];
                if n.mv == PASS {
                    if p.or || !n.or {
                        return Err(at("a pass child must be an OR node under an AND node"));
                    }
                } else if n.or == p.or {
                    return Err(at("OR and AND levels do not alternate"));
                }
            }
            if n.state != State::Expanded {
                continue;
            }
            if n.or {
                if n.pass != NONE || n.children.len() > n.cands.len() || n.children.iter().enumerate().any(|(k, &c)| self.nodes[c as usize].mv != n.cands[k]) {
                    return Err(at("OR children do not follow its candidate list"));
                }
            } else if n.replies_done {
                if n.dn != 0 && n.n_cheap as usize + n.children.len() != n.n_replies as usize {
                    return Err(at("its replies do not add up (proven at expansion + explicit children != replies)"));
                }
            } else if n.pass == NONE || !n.children.is_empty() {
                return Err(at("an AND node waiting for its pass proof needs a pass child and no replies"));
            }
        }
        let mut pos = self.root.clone();
        self.check_moves(0, &mut pos)
    }

    /// Every child's move (and every OR candidate) is legal in its parent's position.
    fn check_moves(&self, i: u32, pos: &mut Position) -> Result<(), String> {
        let n = &self.nodes[i as usize];
        if let Some(&m) = n.cands.iter().find(|&&m| !pos.is_legal(m as usize)) {
            return Err(format!("node {i} [{}]: illegal candidate {}", self.line(i), mv_name(m)));
        }
        if n.pass != NONE {
            flip_side(pos);
            let r = self.check_moves(n.pass, pos);
            flip_side(pos);
            r?;
        }
        for &c in &n.children {
            let m = self.nodes[c as usize].mv;
            if !pos.is_legal(m as usize) {
                return Err(format!("node {c} [{}]: illegal move", self.line(c)));
            }
            pos.make(m as usize);
            let r = self.check_moves(c, pos);
            pos.undo();
            r?;
        }
        Ok(())
    }

    /// The table key (canonical over the 8 symmetries, attacker-salted) of every node's position, and its exact
    /// (orientation-dependent) key `keys[0]`, in node order (one walk with make/undo).
    pub fn node_keys(&self) -> (Vec<u64>, Vec<u64>) {
        let mut tk = vec![0u64; self.nodes.len()];
        let mut ek = vec![0u64; self.nodes.len()];
        let mut pos = self.root.clone();
        fn walk(t: &Tree, i: u32, pos: &mut Position, tk: &mut [u64], ek: &mut [u64]) {
            tk[i as usize] = table_key(pos, t.attacker);
            ek[i as usize] = pos.keys[0];
            let n = &t.nodes[i as usize];
            if n.pass != NONE {
                flip_side(pos);
                walk(t, n.pass, pos, tk, ek);
                flip_side(pos);
            }
            for &c in &n.children {
                pos.make(t.nodes[c as usize].mv as usize);
                walk(t, c, pos, tk, ek);
                pos.undo();
            }
        }
        walk(self, 0, &mut pos, &mut tk, &mut ek);
        (tk, ek)
    }

    /// Transposition statistics of the tree (`dfpn-tree --dups`): positions reached by more than one node.
    pub fn dup_report(&self) -> Vec<String> {
        use std::collections::HashMap;
        let (tk, ek) = self.node_keys();
        let sc = self.subtree_calls();
        let nn = self.nodes.len();
        // live: under no decided or INF ancestor (the nodes the search can still work on)
        let mut live = vec![false; nn];
        let mut depth = vec![0u32; nn];
        for i in 0..nn {
            let n = &self.nodes[i];
            let pl = if n.parent == NONE { true } else { live[n.parent as usize] && { let p = &self.nodes[n.parent as usize]; !p.decided() && p.pn < INF } };
            live[i] = pl;
            depth[i] = if n.parent == NONE { 0 } else { depth[n.parent as usize] + 1 };
        }
        let mut groups: HashMap<u64, Vec<u32>> = HashMap::new();
        for i in 0..nn {
            groups.entry(tk[i]).or_default().push(i as u32);
        }
        let mut out = Vec::new();
        let distinct = groups.len();
        let (mut g2, mut extra, mut extra_open, mut extra_live_open, mut both_open_live) = (0usize, 0usize, 0usize, 0usize, 0usize);
        let (mut same_parent, mut sym_only, mut extra_expanded, mut extra_jobbed) = (0usize, 0usize, 0usize, 0usize);
        let (mut calls_extra, mut sub_calls_extra, mut calls_all) = (0u64, 0u64, 0u64);
        let (mut pass_dups, mut proven_and_open) = (0usize, 0usize);
        let mut by_depth: std::collections::BTreeMap<u32, (usize, usize)> = Default::default();
        let mut biggest: Vec<(u64, u32, usize)> = Vec::new();
        for n in &self.nodes {
            calls_all += n.calls;
        }
        for (_, g) in groups.iter() {
            for &i in g {
                let e = by_depth.entry(depth[i as usize]).or_default();
                e.0 += 1;
                if g.len() > 1 {
                    e.1 += 1;
                }
            }
            if g.len() < 2 {
                continue;
            }
            g2 += 1;
            extra += g.len() - 1;
            // the first created node is the "owner"; the rest are extra copies
            let first = g[0];
            let any_proven = g.iter().any(|&i| self.nodes[i as usize].pn == 0);
            let n_open_live = g.iter().filter(|&&i| live[i as usize] && !self.nodes[i as usize].decided()).count();
            if n_open_live >= 2 {
                both_open_live += 1;
            }
            if any_proven && g.iter().any(|&i| live[i as usize] && !self.nodes[i as usize].decided()) {
                proven_and_open += 1;
            }
            let ps: Vec<u32> = g.iter().map(|&i| self.nodes[i as usize].parent).collect();
            if ps.iter().any(|p| ps.iter().filter(|q| *q == p).count() > 1) {
                same_parent += 1;
            }
            if g.iter().any(|&i| ek[i as usize] != ek[first as usize]) {
                sym_only += 1;
            }
            if g.iter().any(|&i| self.nodes[i as usize].mv == PASS) {
                pass_dups += 1;
            }
            let mut gsub = 0u64;
            let mut gmax = 0u64;
            for &i in g {
                let n = &self.nodes[i as usize];
                gsub += sc[i as usize];
                gmax = gmax.max(sc[i as usize]);
                if i == first {
                    continue;
                }
                if !n.decided() {
                    extra_open += 1;
                    if live[i as usize] {
                        extra_live_open += 1;
                    }
                }
                if n.state == State::Expanded {
                    extra_expanded += 1;
                }
                if n.jobs > 0 {
                    extra_jobbed += 1;
                }
                calls_extra += n.calls;
            }
            // the work on the group's subtrees beyond the largest one (what a shared node would have saved at most)
            sub_calls_extra += gsub - gmax;
            biggest.push((gsub - gmax, first, g.len()));
        }
        biggest.sort_unstable_by(|a, b| b.cmp(a));
        // redundant work without double counting: a node is redundant when it or an ancestor is a copy other than
        // the one with the largest subtree in its group (the work a shared node would have saved)
        let mut keep: HashMap<u64, u32> = HashMap::new();
        for (k, g) in groups.iter() {
            if g.len() > 1 {
                keep.insert(*k, *g.iter().max_by_key(|&&i| (sc[i as usize], std::cmp::Reverse(i))).unwrap());
            }
        }
        let mut red = vec![false; nn];
        let (mut red_calls, mut red_nodes) = (0u64, 0usize);
        for i in 0..nn {
            let n = &self.nodes[i];
            let up = n.parent != NONE && red[n.parent as usize];
            let me = keep.get(&tk[i]).is_some_and(|&k| k != i as u32);
            red[i] = up || me;
            if red[i] {
                red_calls += n.calls;
                red_nodes += 1;
            }
        }
        out.push(format!("nodes {nn}, distinct positions {distinct}, positions with 2+ nodes {g2}, extra nodes {extra} ({:.2}% of nodes)", 100.0 * extra as f64 / nn as f64));
        out.push(format!("  redundant (in or under a copy other than the largest): {red_nodes} nodes ({:.2}%), {red_calls} job MID calls ({:.2}% of the tree's job calls)", 100.0 * red_nodes as f64 / nn as f64, 100.0 * red_calls as f64 / calls_all.max(1) as f64));
        out.push(format!("  groups with 2+ nodes open and live {both_open_live}; groups with a proven copy and a live open copy {proven_and_open}"));
        out.push(format!("  extra copies: {extra_open} undecided ({extra_live_open} live), {extra_expanded} expanded, {extra_jobbed} with jobs; groups under one parent {same_parent}; symmetric-only {sym_only}; with a pass child {pass_dups}"));
        out.push(format!("  MID calls: all node jobs {calls_all}; jobs on extra copies {calls_extra} ({:.2}%); subtree calls beyond the largest copy {sub_calls_extra} ({:.2}% of the tree's job calls)", 100.0 * calls_extra as f64 / calls_all.max(1) as f64, 100.0 * sub_calls_extra as f64 / calls_all.max(1) as f64));
        let bd: Vec<String> = by_depth.iter().map(|(d, (a, b))| format!("{d}:{b}/{a}")).collect();
        out.push(format!("  by depth (nodes in dup groups / nodes): {}", bd.join(" ")));
        for (c, f, k) in biggest.iter().take(12) {
            let n = &self.nodes[*f as usize];
            out.push(format!("  dup x{k} [{}] {} pn {} dn {} extra subtree calls {c}", self.line(*f), self.kind(*f), num(n.pn), num(n.dn)));
        }
        out
    }

    /// Writes the tree to `path` (flushed to disk before it replaces the old file).
    pub fn save(&self, path: &str) -> std::io::Result<()> {
        write_synced(path, self.to_text().as_bytes())
    }

    pub fn load(path: &str, o: TreeOpts) -> Result<Tree, String> {
        let s = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        Tree::from_text(&s, o)
    }

    /// `load`, also returning the bytes it parsed (the resume gate hashes the same bytes for the strict whitelist,
    /// not a second read of the file).
    pub fn load_with_bytes(path: &str, o: TreeOpts) -> Result<(Tree, Vec<u8>), String> {
        let b = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let s = std::str::from_utf8(&b).map_err(|e| format!("{path}: {e}"))?;
        let t = Tree::from_text(s, o)?;
        Ok((t, b))
    }

    /// Hygiene at a `dfpn-tree --resume` of this tree (read from `bytes`, which the strict whitelist hashes) into
    /// table `tt`, before its proofs reach the table: the gate (`hygiene::check_input`: a run without
    /// infinite-board options resumes only a strict or whitelisted tree), then the uncertified modes its proofs
    /// rest on (its `uncertified` line, e.g. Gomoku mode's), refused unless `uncertified_ok`
    /// (`--load-proofs-uncertified`) or this run's own jobs use such a mode. When both pass: the mode the tree saves
    /// from now on (`TAGGED`, the run's mode, the tree's assumption bits), the taint it brings into the table, and
    /// the table marked uncertified as the tree is, so this run's files say so. Err: why not, for after the path
    /// ("cannot resume: PATH ..."); nothing is changed then.
    pub fn resume_hygiene(&mut self, bytes: &[u8], tt: &Table, uncertified_ok: bool) -> Result<crate::hygiene::Admit, String> {
        use crate::hygiene::*;
        let a = check_input(gate(), run_mode(), "tree file", false, self.file_mode, &mut || Ok(crate::sha256::digest(bytes)))?;
        if self.uncertified != 0 {
            let own = self.o.job.gomoku != 0 || (self.o.job.rzs > 0 && self.o.job.zone_transfer > 0);
            if !own && !uncertified_ok {
                return Err(format!(
                    "rests on proofs of modes whose soundness is not certified ({}): add --load-proofs-uncertified to resume it (this run's files are then marked the same)",
                    crate::dfpn::uncertified_names(self.uncertified)
                ));
            }
        }
        // `a.bits` holds no key family (`Admit::bits`): the tree's files take the run's own
        self.mode = TAGGED | run_mode() | a.bits;
        tt.note_loaded_mode(a.bits);
        if self.uncertified != 0 {
            tt.mark_uncertified(self.uncertified);
        }
        Ok(a)
    }
}

/// `--replay-log` on the command line (read once): the reply stage prints one line per AND node on its pass-proof
/// replays (diagnostics only).
fn replay_log() -> bool {
    static LOG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *LOG.get_or_init(|| std::env::args().any(|a| a == "--replay-log"))
}

/// Whether the table's entry for pass position `tpl` can be replayed as a template by `d` (`Dfpn::template_ok`:
/// a proof, not one made by transfer, a `LOADED` one only with `ProveOpts::loaded_hints`).
fn pass_template_ok(d: &Dfpn, tt: &Table, tpl: &Position, att: u8) -> bool {
    tt.get(table_key(tpl, att)).is_some_and(|e| d.template_ok(&e))
}

/// The indices of `moves` in order of descending Chebyshev distance from `pos`'s last move (ties, and a position
/// with no last move, keep their order): the replies the pass proof most likely still refutes come first.
fn far_first(pos: &Position, moves: &[u16], idx: Vec<usize>) -> Vec<usize> {
    let mut idx = idx;
    if pos.move_count > 0 {
        let last = pos.hist[pos.move_count - 1] as usize;
        idx.sort_by_key(|&k| std::cmp::Reverse(cheb(moves[k] as usize, last)));
    }
    idx
}

/// Replays template `tpl` into the positions `pos` + `moves[k]` for `k` in `order`, until replays mostly fail:
/// after `giveup.0` tries with fewer than one in `giveup.1` proven, the rest are not tried (as df-pn's pass stage
/// gives up, dfpn.rs). Returns which were proven (indexed like `moves`), the tries and whether it gave up; None
/// when stopped.
#[allow(clippy::too_many_arguments)]
/// `d.replay` with the tree's repairs (`ProveOpts::replay_repair`, docs/lab/e7-replay-diagnosis.md fix 5): a hole in
/// the template (a lattice-merged member, an evicted entry, an unplayable counterpart) gets a bounded df-pn search
/// of the exact position, drawn from the replay's budget, instead of failing the whole replay.
fn tree_replay(d: &mut Dfpn, q: &mut Position, tpl: &Position, budget: i64) -> bool {
    let n = d.o.replay_repair;
    if n == 0 {
        return d.replay(q, tpl, budget);
    }
    let r0 = d.set_repair(n, true);
    let ok = d.replay(q, tpl, budget);
    d.set_repair(r0.0, r0.1);
    crate::dfpn::REPLAY_FIX[2].fetch_add(1, Relaxed);
    if ok {
        crate::dfpn::REPLAY_FIX[3].fetch_add(1, Relaxed);
    }
    ok
}

fn replay_into(d: &mut Dfpn, pos: &Position, tpl: &Position, moves: &[u16], order: &[usize], giveup: (u32, u32), budget: i64, stop: &AtomicBool, mut steps: Option<&mut Vec<u64>>, seed: u32) -> Option<(Vec<bool>, u32, bool)> {
    let mut proven = vec![false; moves.len()];
    // `seed`: tries and hits already counted (`--near-seed`: the far replies `--near` dropped)
    let (mut tries, mut hits) = (seed, seed);
    for &k in order {
        if stop.load(Relaxed) {
            return None;
        }
        if tries >= giveup.0 && hits * giveup.1 < tries {
            return Some((proven, tries, true));
        }
        tries += 1;
        let mut q = pos.clone();
        q.make(moves[k] as usize);
        d.limit = u64::MAX;
        let n0 = d.stats.sim_nodes;
        if tree_replay(d, &mut q, tpl, budget) {
            proven[k] = true;
            hits += 1;
        }
        if let Some(st) = steps.as_deref_mut() {
            st[k] += d.stats.sim_nodes - n0;
        }
    }
    // a replay cut off by the stop flag fails: not a result
    if stop.load(Relaxed) {
        return None;
    }
    Some((proven, tries, false))
}

/// The defender's replies at AND position `pos` against the proof of its pass position (if the table has one
/// that `d` can replay): each class of legal reply is proven at once, by the table, by replaying the pass proof,
/// or left open (with its prior, read afresh). Every reply is first looked up (a real disproof in the table ends
/// the stage at once, whatever the replays would do); then the rest are replayed far from the last move first,
/// until the replays mostly fail (`giveup`, as `replay_into`); the replies not replayed are open like the failed
/// ones, so the accounting (proven at expansion + open = replies) holds. The open replies come in `sym_replies`
/// order. None: stopped meanwhile.
///
/// With `--reply-jobs N` (`andx`, off by default) the replies still open then get a df-pn job of their own, far
/// from the last move first, as `dfpn-opening`'s round 0: N MID calls each by `d` (the worker's search, in the
/// tree's certified job modes), on the shared table. A reply is proven at expansion only when its own job proves
/// it (or the table has proven it meanwhile); after each job the reply's prior is read again, and a real disproof
/// ends the stage as one found by the lookups does. The jobs stop at `--reply-jobs-total` MID calls, or after T
/// tries with fewer than one in R proven (`--reply-giveup "T,R"`); the replies not tried stay open, so the
/// accounting is unchanged. With `--reply-jobs-final M`, when the jobs tried every open reply and left at most
/// `--reply-jobs-few` K open after proving at least K, each of those gets one more job of M calls (same rules, no
/// give-up). Each AND node's jobs get one line on stderr.
///
/// Playout triage (`--reply-gpu` and its flags, `andx::TriageOpts` and src/triage.rs; off by default): after the
/// lookups every reply gets a playout score (the attacker's share of the games after it). With `--reply-jobs-order
/// easy` the mini-jobs run easiest first (highest score; ties far-first); with `--reply-skip-below S` a reply scored
/// below S gets no mini-job (it stays open like a reply not tried; the final jobs still count it open); with
/// `--reply-order hard` the open replies come hardest first (lowest score; ties in `sym_replies` order); with
/// `--reply-start-pn K` an open reply without a table entry comes as `Prior::Open(1 + K x its hardness rank, 1)`.
/// The scores only order and select work: the replies are proven exactly as above. The stage's line gains the
/// triage's counts, and a `reply triage` line logs every reply's score and fate. Scores not answered in time leave
/// the stage as without the flags.
#[allow(clippy::too_many_arguments)]
fn reply_stage(d: &mut Dfpn, tt: &Table, pos: &Position, att: u8, width: u8, budget: i64, giveup: (u32, u32), stop: &AtomicBool) -> Option<(Vec<(u16, Prior)>, u32, u32, bool, bool)> {
    use crate::triage::fate;
    let mut tpl = pos.clone();
    flip_side(&mut tpl);
    let tpl_ok = pass_template_ok(d, tt, &tpl, att);
    let quiet = ib_quiet(d, pos);
    let rs = sym_replies_q(pos, quiet);
    // `--near-seed` (src/ib.rs): the replies `--near` dropped count as replayed and proven, up to half the rule's
    // minimum (the board run replays them first, far first, and mostly proves them)
    let ibo = crate::ib::get();
    let mut seed = if ibo.near_seed && ibo.near > 0 && quiet { giveup.0 / 2 } else { 0 };
    // `--near-seed-full`: every reply `--near` dropped (or merged away) counts
    if ibo.near_seed_full && ibo.near > 0 && quiet {
        seed = seed.max(pos.legal_moves().len().saturating_sub(rs.len()) as u32);
    }
    let mut proven = vec![false; rs.len()];
    let mut cheap = 0u32;
    // each reply's fate in this stage and its jobs' seconds (for the triage's log only)
    let mut fates = vec![[fate::NOT_TRIED, fate::NONE]; rs.len()];
    let mut job_secs = vec![0f32; rs.len()];
    // every reply against the rules and the table first: proven at once, or a real disproof
    for (k, &r) in rs.iter().enumerate() {
        let mut q = pos.clone();
        q.make(r as usize);
        match prior(tt, &q, att, width) {
            Prior::Proven(_) => {
                proven[k] = true;
                cheap += 1;
                fates[k][0] = fate::TABLE;
            }
            Prior::Disproved => return Some((Vec::new(), rs.len() as u32, cheap, true, tpl_ok)),
            _ => {}
        }
    }
    // the replies' playout scores (`--reply-gpu`): hints for the order of the work below, never a result
    let tg = crate::andx::triage();
    let t_sc = Instant::now();
    let sc: Option<Vec<f32>> = if tg.score { crate::triage::scores(pos, att, &rs, Duration::from_millis(tg.wait_ms)) } else { None };
    let sc_ms = t_sc.elapsed().as_secs_f64() * 1e3;
    // RZS (`ProveOpts::rzs`, an exploration mode; `rzs_census`: counting only): the pass proof's zone, the open
    // replies it covers, and (with `rzs` and proof transfer) those replies proven by transfer before any replay
    let rz = tpl_ok && (d.o.rzs_census || d.o.rzs > 0);
    let mut cov = vec![false; rs.len()];
    let mut rzs_steps = vec![0u64; rs.len()];
    let mut rzs_jobs = vec![0u64; rs.len()];
    let (mut rz_kind, mut rz_open, mut rz_cov, mut rz_moved) = (0usize, [0u32; 4], [0u32; 4], 0u32);
    let mut rz_miss = String::new();
    let rz_pre: Vec<bool> = proven.clone();
    let mut rz_tr = vec![false; rs.len()];
    if rz {
        let (mut p, mut t) = (pos.clone(), tpl.clone());
        d.limit = u64::MAX;
        let (kind, z, cv) = d.rzs_cover(&mut p, &mut t, &rs, d.o.rzs_census);
        rz_kind = kind;
        if let (Some(zz), true) = (&z, d.o.rzs_survey) {
            rz_miss = format!(" (survey: {} quiet layers{})", zz.q, if zz.ct > 0 { ", capture nodes walked through" } else { "" });
        }
        if kind == crate::dfpn::zone::KIND_MISSING {
            rz_miss = format!(" ({} at {})", crate::dfpn::zone::MISS_KINDS[d.zmiss_why as usize], d.zmiss_at.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>().join(" "));
        }
        for k in 0..rs.len() {
            if !proven[k] {
                let dc = crate::dfpn::zone::dist_class(pos, rs[k] as usize);
                rz_open[dc] += 1;
                rz_cov[dc] += cv[k] as u32;
            }
        }
        if z.is_some() && d.o.rzs > 0 && d.o.zone_transfer > 0 && !d.o.rzs_census {
            for k in 0..rs.len() {
                if !proven[k] && cv[k] {
                    let mut q = pos.clone();
                    q.make(rs[k] as usize);
                    d.limit = u64::MAX;
                    if d.pass_transfer(&mut q, &mut t) {
                        proven[k] = true;
                        cheap += 1;
                        rz_moved += 1;
                        rz_tr[k] = true;
                    }
                }
            }
        }
        cov = cv;
    }
    if tpl_ok {
        let order = far_first(pos, &rs, (0..rs.len()).filter(|&k| !proven[k]).collect());
        let (t0, c0, n0) = (Instant::now(), d.stats.mid_calls, order.len());
        let (hit, tries, gave_up) = replay_into(d, pos, &tpl, &rs, &order, giveup, budget, stop, if rz { Some(&mut rzs_steps) } else { None }, seed)?;
        let hits = hit.iter().filter(|&&x| x).count();
        if replay_log() {
            eprintln!(
                "reply replays [{}]: {hits}/{tries} proven by replaying the pass proof ({} of {} replies open after the lookups{}); budget {budget}, probe {}; {} MID calls, {:.1} s",
                pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
                n0,
                rs.len(),
                if gave_up { ", gave up" } else { "" },
                if d.o.replay_probe > 0 { d.o.replay_probe } else { d.o.probe_nodes },
                d.stats.mid_calls - c0,
                t0.elapsed().as_secs_f64()
            );
        }
        for k in 0..rs.len() {
            if hit[k] {
                proven[k] = true;
                cheap += 1;
                fates[k][0] = fate::REPLAY;
            }
        }
    }
    let rz_after_replay: Vec<bool> = proven.clone();
    if stop.load(Relaxed) {
        return None;
    }
    // `twin_replay` (off by default): each reply still open with a proven mirror or shift twin in the table gets
    // that twin's proof replayed through the cell map (twin.rs; every step re-checked here), nearest the last move
    // first: near replies hold most of the work, far ones are cheap for the pass proof and the reply jobs
    if d.o.twin_replay {
        let (t0, c0) = (Instant::now(), d.stats.mid_calls);
        let (mut tries, mut hits) = (0u32, 0u32);
        let mut order = far_first(pos, &rs, (0..rs.len()).filter(|&k| !proven[k]).collect());
        order.reverse();
        for k in order {
            if stop.load(Relaxed) {
                return None;
            }
            let mut q = pos.clone();
            q.make(rs[k] as usize);
            match prior(tt, &q, att, width) {
                Prior::Proven(_) => {
                    proven[k] = true;
                    cheap += 1;
                    continue;
                }
                Prior::Disproved => return Some((Vec::new(), rs.len() as u32, cheap, true, tpl_ok)),
                _ => {}
            }
            d.limit = u64::MAX;
            let n0 = crate::twin::COUNTERS.tries.load(Relaxed);
            if crate::twin::prove_by_twin(d, tt, &mut q, att, d.o.twin_reply_budget.min(d.o.twin_budget)).is_some() {
                proven[k] = true;
                cheap += 1;
                hits += 1;
                crate::twin::COUNTERS.replies.fetch_add(1, Relaxed);
            }
            tries += (crate::twin::COUNTERS.tries.load(Relaxed) > n0) as u32;
        }
        if stop.load(Relaxed) {
            return None;
        }
        if tries > 0 {
            eprintln!(
                "twin replays [{}]: {hits} of {tries} replies with a proven twin proven by it; {} MID calls, {:.1} s",
                pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
                d.stats.mid_calls - c0,
                t0.elapsed().as_secs_f64()
            );
        }
    }
    let ax = crate::andx::get();
    // `--par-split` (off by default): the same mini-jobs, shared with other workers
    if ax.reply_jobs > 0 && crate::par::get().split > 0 {
        match reply_jobs_shared(d, tt, pos, att, width, &rs, &mut proven, &mut cheap, &ax, stop) {
            None => return None,
            Some(true) => return Some((Vec::new(), rs.len() as u32, cheap, true, tpl_ok)),
            Some(false) => {}
        }
    }
    if ax.reply_jobs > 0 && crate::par::get().split == 0 {
        let (t0, c0) = (Instant::now(), d.stats.mid_calls);
        let (mut tries, mut hits, mut meanwhile) = (0u32, 0u32, 0u32);
        let (mut ftries, mut fhits) = (0u32, 0u32);
        let (gt, gr) = ax.reply_giveup;
        let mut why = "all tried";
        // triage counts: mini-jobs skipped, and the failed mini-jobs' scores and seconds
        let (mut skipped, mut fail_n, mut fail_sum, mut fail_secs) = (0u32, 0u32, 0f64, 0f64);
        // the mini-jobs (`reply_jobs` calls each), then, at a wide node (the mini-jobs proved at least K replies)
        // that they left with at most K open, a final job each (K = `reply_jobs_few`)
        for round in 0..2 {
            let open: Vec<usize> = (0..rs.len()).filter(|&k| !proven[k]).collect();
            let budget = if round == 0 { ax.reply_jobs } else { ax.reply_jobs_final };
            let few = ax.reply_jobs_few.max(1);
            if round == 1 && (budget == 0 || why != "all tried" || open.is_empty() || open.len() > few || (hits as usize) < few) {
                break;
            }
            let mut order = far_first(pos, &rs, open);
            if let (0, Some(s)) = (round, &sc) {
                // the triage's mini-job skips and order (the final jobs keep far-first)
                if let Some(min) = tg.skip_below {
                    order.retain(|&k| {
                        let keep = s[k] >= min;
                        if !keep {
                            skipped += 1;
                            fates[k][0] = fate::SKIPPED;
                        }
                        keep
                    });
                }
                if tg.jobs_easy {
                    // easiest first; the sort is stable, so ties stay far-first
                    order.sort_by(|&a, &b| s[b].total_cmp(&s[a]));
                }
            }
            for k in order {
                if stop.load(Relaxed) {
                    return None;
                }
                if d.stats.mid_calls - c0 >= ax.reply_jobs_total {
                    why = "total budget used";
                    break;
                }
                if round == 0 && tries >= gt && (hits as u64) * (gr as u64) < tries as u64 {
                    why = "gave up";
                    break;
                }
                let mut q = pos.clone();
                q.make(rs[k] as usize);
                // proven (or really disproved) since the lookups: by an earlier job or replay here (a
                // transposition), or by another worker
                match prior(tt, &q, att, width) {
                    Prior::Proven(_) => {
                        proven[k] = true;
                        cheap += 1;
                        meanwhile += 1;
                        fates[k][round] = fate::MEANWHILE;
                        continue;
                    }
                    Prior::Disproved => return Some((Vec::new(), rs.len() as u32, cheap, true, tpl_ok)),
                    _ => {}
                }
                // `twin_replay`: a twin proven meanwhile (by an earlier job of this stage, say), replayed first
                if d.o.twin_replay {
                    d.limit = u64::MAX;
                    if crate::twin::prove_by_twin(d, tt, &mut q, att, d.o.twin_reply_budget.min(d.o.twin_budget)).is_some() {
                        proven[k] = true;
                        cheap += 1;
                        meanwhile += 1;
                        crate::twin::COUNTERS.replies.fetch_add(1, Relaxed);
                        continue;
                    }
                }
                if round == 0 {
                    tries += 1;
                } else {
                    ftries += 1;
                }
                let tj = Instant::now();
                d.limit = d.stats.mid_calls + budget;
                let cj = d.stats.mid_calls;
                // `stone_hint` (off by default): the pass proof's moves first at the job's attacker nodes
                d.hint_stone = if d.o.stone_hint { Some(rs[k]) } else { None };
                let r = d.solve(&mut q);
                d.hint_stone = None;
                rzs_jobs[k] += d.stats.mid_calls - cj;
                if stop.load(Relaxed) {
                    return None;
                }
                let secs = tj.elapsed().as_secs_f64();
                job_secs[k] += secs as f32;
                // proven by its job, or by the table (another worker's proof of it meanwhile): a proof of the
                // reply's own position either way, as the lookups take it
                match prior(tt, &q, att, width) {
                    Prior::Disproved => return Some((Vec::new(), rs.len() as u32, cheap, true, tpl_ok)),
                    Prior::Proven(_) => {}
                    _ if r == Some(true) => {}
                    _ => {
                        fates[k][round] = if round == 0 { fate::FAILED } else { fate::FINAL_FAILED };
                        if round == 0 {
                            fail_n += 1;
                            fail_secs += secs;
                            if let Some(s) = &sc {
                                fail_sum += s[k] as f64;
                            }
                        }
                        continue;
                    }
                }
                fates[k][round] = if round == 0 { fate::PROVEN } else { fate::FINAL_PROVEN };
                proven[k] = true;
                cheap += 1;
                if round == 0 {
                    hits += 1;
                } else {
                    fhits += 1;
                }
            }
        }
        if tries + meanwhile > 0 {
            let left = proven.iter().filter(|&&x| !x).count();
            // the triage's counts (nothing without `--reply-gpu`: the line is then as before)
            let extra = if !tg.score {
                String::new()
            } else if sc.is_none() {
                format!("; triage: not scored ({sc_ms:.0} ms), failed mini-jobs {fail_n} in {fail_secs:.1} s")
            } else {
                format!(
                    "; triage: {} replies scored in {sc_ms:.0} ms, {skipped} skipped, failed mini-jobs {fail_n} in {fail_secs:.1} s, mean score {}",
                    rs.len(),
                    if fail_n > 0 { format!("{:.3}", fail_sum / fail_n as f64) } else { "-".to_string() }
                )
            };
            eprintln!(
                "reply jobs [{}]: {hits}/{tries} proven by their jobs, {meanwhile} by the table meanwhile, {left} of {} replies left open ({why}; final jobs {fhits}/{ftries}); {} MID calls, {:.1} s{extra}",
                pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
                rs.len(),
                d.stats.mid_calls - c0,
                t0.elapsed().as_secs_f64()
            );
        }
    }
    // the open replies: `sym_replies` order, or hardest first (`--reply-order hard`; the sort is stable, so ties keep
    // that order)
    let mut open_idx: Vec<usize> = (0..rs.len()).filter(|&k| !proven[k]).collect();
    if let (true, Some(s)) = (tg.order_hard, &sc) {
        open_idx.sort_by(|&a, &b| s[a].total_cmp(&s[b]));
    }
    // starting proof numbers of the open replies without a table entry (`--reply-start-pn K`): 1 + K x hardness rank
    let ranks: Option<Vec<f64>> = match (&sc, tg.start_pn) {
        (Some(s), k) if k > 0 => Some(crate::triage::hardness_ranks(s, &open_idx)),
        _ => None,
    };
    if rz {
        // one line per AND node: the pass proof's kind, the open replies (after the lookups) by distance and those
        // its zone covers, then where the replay and job work went
        let sum = |v: &[u64], f: &dyn Fn(usize) -> bool| -> u64 { (0..rs.len()).filter(|&k| f(k)).map(|k| v[k]).sum() };
        let n = |f: &dyn Fn(usize) -> bool| -> usize { (0..rs.len()).filter(|&k| f(k)).count() };
        eprintln!(
            "rzs [{}]: pass proof {}{}; open {:?} (dist 1-2/3-4/5-6/7+), covered {:?}, transferred {rz_moved}; replay steps covered {} of {}, covered replies proven by replay {}; job calls covered {} of {}, covered proven by jobs {}; left open {} (covered {})",
            pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
            crate::dfpn::zone::RZS_KINDS[rz_kind],
            rz_miss,
            rz_open,
            rz_cov,
            sum(&rzs_steps, &|k| cov[k]),
            sum(&rzs_steps, &|_| true),
            n(&|k| cov[k] && !rz_pre[k] && !rz_tr[k] && rz_after_replay[k]),
            sum(&rzs_jobs, &|k| cov[k]),
            sum(&rzs_jobs, &|_| true),
            n(&|k| cov[k] && proven[k] && !rz_after_replay[k]),
            n(&|k| !proven[k]),
            n(&|k| cov[k] && !proven[k]),
        );
    }
    let mut open = Vec::new();
    for (j, &k) in open_idx.iter().enumerate() {
        let r = rs[k];
        let mut q = pos.clone();
        q.make(r as usize);
        let mut p = prior(tt, &q, att, width);
        if let (Prior::Unknown, Some(rk)) = (p, &ranks) {
            // the number of an unproven node: at least 1 and below INF (`add_child` applies the reply floor on top)
            p = Prior::Open(crate::triage::start_pn(tg.start_pn, rk[j]), 1);
        }
        open.push((r, p));
    }
    debug_assert_eq!(cheap as usize + open.len(), rs.len());
    if tg.score {
        let rec = crate::triage::StageRecord {
            line: pos.moves(),
            replies: rs.clone(),
            scores: sc,
            fates,
            secs: job_secs,
            wait_ms: sc_ms,
            explicit: open.iter().map(|x| x.0).collect(),
        };
        eprintln!("{}", crate::triage::stage_line(&rec));
        crate::triage::record(rec);
    }
    Some((open, rs.len() as u32, cheap, false, tpl_ok))
}

/// `reply_stage`'s mini-jobs shared with other workers (`--par-split`, `par::Stage`): the same rounds, order,
/// budgets, give-up and total rules, with every worker's jobs counted. The helpers' MID calls are added to the
/// job's (`par::take_extra`). Some(true): a reply is really disproved; None: stopped.
#[allow(clippy::too_many_arguments)]
fn reply_jobs_shared(d: &mut Dfpn, tt: &Table, pos: &Position, att: u8, width: u8, rs: &[u16], proven: &mut [bool], cheap: &mut u32, ax: &crate::andx::AndxOpts, stop: &AtomicBool) -> Option<bool> {
    use crate::par::{DISPROVED, PROVEN_JOB, PROVEN_TABLE, Stage, WHY_ALL};
    let t0 = Instant::now();
    let (mut tries, mut hits, mut meanwhile, mut ftries, mut fhits) = (0u32, 0u32, 0u32, 0u32, 0u32);
    let (mut used, mut helped, mut waited) = (0u64, 0u64, 0f64);
    let mut why = WHY_ALL;
    for round in 0..2 {
        let open: Vec<usize> = (0..rs.len()).filter(|&k| !proven[k]).collect();
        let budget = if round == 0 { ax.reply_jobs } else { ax.reply_jobs_final };
        let few = ax.reply_jobs_few.max(1);
        if round == 1 && (budget == 0 || why != WHY_ALL || open.is_empty() || open.len() > few || (hits as usize) < few) {
            break;
        }
        let order = far_first(pos, rs, open);
        let giveup = if round == 0 { Some(ax.reply_giveup) } else { None };
        let st = std::sync::Arc::new(Stage::new(tt, pos, att, width, order.iter().map(|&k| rs[k]).collect(), budget, giveup, ax.reply_jobs_total.saturating_sub(used)));
        let wait = st.run_owned(d, tt, stop);
        let h = st.helper_calls.load(Relaxed);
        used += st.calls.load(Relaxed);
        helped += h;
        waited += wait;
        crate::par::add_extra_calls(h, wait);
        if stop.load(Relaxed) {
            return None;
        }
        let mut disproved = false;
        for (j, &k) in order.iter().enumerate() {
            match st.status[j].load(Relaxed) {
                PROVEN_JOB => {
                    proven[k] = true;
                    *cheap += 1;
                }
                PROVEN_TABLE => {
                    proven[k] = true;
                    *cheap += 1;
                    meanwhile += 1;
                }
                DISPROVED => disproved = true,
                _ => {}
            }
        }
        if disproved {
            return Some(true);
        }
        let (t, hh) = (st.tries.load(Relaxed), st.hits.load(Relaxed));
        if round == 0 {
            tries += t;
            hits += hh;
        } else {
            ftries += t;
            fhits += hh;
        }
        why = st.why.load(Relaxed);
    }
    if tries + meanwhile > 0 {
        let left = proven.iter().filter(|&&x| !x).count();
        let why = ["all tried", "total budget used", "gave up", "disproved"][why as usize];
        eprintln!(
            "reply jobs [{}]: {hits}/{tries} proven by their jobs, {meanwhile} by the table meanwhile, {left} of {} replies left open ({why}; final jobs {fhits}/{ftries}); {used} MID calls ({helped} by helpers), {:.1} s (waited {waited:.1} s for helpers)",
            pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
            rs.len(),
            t0.elapsed().as_secs_f64()
        );
    }
    Some(false)
}

impl Tree {
    /// Replays pass proofs into wide AND nodes again (`dfpn-tree --rereplay-wide`, once after a resume, before the
    /// workers start): for AND nodes expanded while their pass proof could not be replayed (a `LOADED` one before
    /// `ProveOpts::loaded_hints`, or one the table had lost), whose replies all became explicit. For every
    /// expanded, undecided AND node with its replies done, under no decided ancestor, with at least `min_fresh`
    /// explicit replies that are fresh (no job yet), undecided and not held: if the table holds a proof of its pass
    /// position that `d` can replay (`Dfpn::template_ok`), it is replayed into those replies, far from the last
    /// move first, until the replays mostly fail (`giveup`, as the reply stage; `budget` steps each). A reply
    /// proven by its replay is set as a sibling push sets it (proven by replay) and backed up, so the node is
    /// proven only when every reply is. One `log` line per node tried. Returns (nodes tried, replies proven).
    #[allow(clippy::too_many_arguments)]
    pub fn rereplay_wide(&mut self, d: &mut Dfpn, tt: &Table, min_fresh: usize, giveup: (u32, u32), budget: i64, stop: &AtomicBool, log: &dyn Fn(&str)) -> (usize, usize) {
        let att = self.attacker;
        let (mut tried, mut proven) = (0usize, 0usize);
        let ands: Vec<u32> = (0..self.nodes.len() as u32)
            .filter(|&i| {
                let n = &self.nodes[i as usize];
                !n.or && n.state == State::Expanded && n.replies_done
            })
            .collect();
        for i in ands {
            if stop.load(Relaxed) {
                break;
            }
            // decided meanwhile (by the proofs found so far), or under a decided ancestor: nothing to gain
            let mut j = i;
            while j != NONE && !self.nodes[j as usize].decided() {
                j = self.nodes[j as usize].parent;
            }
            if j != NONE {
                continue;
            }
            let kids: Vec<u32> = self.nodes[i as usize]
                .children
                .iter()
                .copied()
                .filter(|&c| {
                    let n = &self.nodes[c as usize];
                    n.state == State::Fresh && !n.decided() && !n.busy && n.alias == NONE
                })
                .collect();
            if kids.is_empty() || kids.len() < min_fresh {
                continue;
            }
            let pos = self.position(i);
            let mut tpl = pos.clone();
            flip_side(&mut tpl);
            if !pass_template_ok(d, tt, &tpl, att) {
                continue;
            }
            let loaded = tt.get(table_key(&tpl, att)).is_some_and(|e| e.width == crate::dfpn::LOADED);
            let moves: Vec<u16> = kids.iter().map(|&c| self.nodes[c as usize].mv).collect();
            let order = far_first(&pos, &moves, (0..moves.len()).collect());
            let (t0, c0) = (Instant::now(), d.stats.mid_calls);
            let r = replay_into(d, &pos, &tpl, &moves, &order, giveup, budget, stop, None, 0);
            let (calls, secs) = (d.stats.mid_calls - c0, t0.elapsed().as_secs_f64());
            self.calls += calls;
            self.secs += secs;
            let Some((hit, tries, gave_up)) = r else {
                // stopped: the replays that worked are proofs in the table, which the tree closes when it gets there
                log(&format!("re-replay [{}]: stopped; {calls} MID calls, {secs:.1} s", self.line(i)));
                break;
            };
            tried += 1;
            let mut k = 0;
            for (x, &c) in kids.iter().enumerate() {
                if !hit[x] {
                    continue;
                }
                // as `apply` sets a reply proven by a sibling push
                let n = &mut self.nodes[c as usize];
                if !n.decided() {
                    n.pn = 0;
                    n.dn = INF;
                    n.how = how::REPLAY;
                    n.wd = false;
                    if n.state == State::Fresh {
                        n.state = State::Leaf;
                    }
                }
                k += 1;
                self.backup(c, tt);
            }
            proven += k;
            log(&format!(
                "re-replay [{}]: {k}/{} proven{}{}; {calls} MID calls, {secs:.1} s; root pn {} dn {}",
                self.line(i),
                kids.len(),
                if gave_up { format!(" (gave up after {tries} replays)") } else { String::new() },
                if loaded { ", LOADED template" } else { "" },
                num(self.nodes[0].pn),
                num(self.nodes[0].dn)
            ));
        }
        (tried, proven)
    }
}

/// Settings of effort-share widening (`Tree::effort_widen`): the command line's `--effort-share S` (MID calls; 0,
/// the default, is off: the tree runs exactly as without it), `--effort-pow P` (default 2) and `--effort-every K`
/// (pieces of work applied between checks, default 32). They are read from the process's arguments (not
/// `TreeOpts`), so give them again on every resume.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffortOpts {
    pub share: u64,
    pub pow: u32,
    pub every: u64,
}

impl Default for EffortOpts {
    fn default() -> Self {
        EffortOpts { share: 0, pow: 2, every: 32 }
    }
}

impl EffortOpts {
    /// The settings in `args` (a value that does not parse keeps the default, as the other flags do).
    pub fn from_args(args: &[String]) -> EffortOpts {
        fn get<T: std::str::FromStr>(args: &[String], k: &str, d: T) -> T {
            args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).and_then(|v| v.parse().ok()).unwrap_or(d)
        }
        let d = EffortOpts::default();
        EffortOpts { share: get(args, "--effort-share", d.share), pow: get(args, "--effort-pow", d.pow), every: get(args, "--effort-every", d.every).max(1) }
    }
}

/// The command line's effort settings, read once.
static EFFORT_ARGS: std::sync::OnceLock<EffortOpts> = std::sync::OnceLock::new();

std::thread_local! {
    /// a test's settings for this thread (and the runs it starts: `run` reads them in its caller's thread)
    static EFFORT_TEST: std::cell::Cell<Option<EffortOpts>> = const { std::cell::Cell::new(None) };
}

/// The effort settings in force on this thread: a test's (`set_effort_for_test`), else the command line's.
pub fn effort_opts() -> EffortOpts {
    EFFORT_TEST.with(|c| c.get()).unwrap_or_else(|| *EFFORT_ARGS.get_or_init(|| EffortOpts::from_args(&std::env::args_os().map(|a| a.to_string_lossy().into_owned()).collect::<Vec<_>>())))
}

/// Tests: effort settings for the calling thread and the runs it starts (None: the command line's again).
pub fn set_effort_for_test(o: Option<EffortOpts>) {
    EFFORT_TEST.with(|c| c.set(o));
}

impl Tree {
    /// For every node, the MID calls of the jobs run on the nodes of its subtree (its own `calls` included). One
    /// reverse pass: a child always comes after its parent in `nodes`.
    pub fn subtree_calls(&self) -> Vec<u64> {
        let mut s: Vec<u64> = self.nodes.iter().map(|n| n.calls).collect();
        for i in (1..self.nodes.len()).rev() {
            let p = self.nodes[i].parent as usize;
            assert!(p < i, "node {i}: its parent {p} does not come before it");
            s[p] += s[i];
        }
        s
    }

    /// Effort-share widening with the settings in force (`effort_opts`); see `effort_widen_with`.
    pub fn effort_widen(&mut self, tt: &Table) -> Vec<String> {
        let o = effort_opts();
        self.effort_widen_with(tt, &o)
    }

    /// Effort-share widening: a wrong candidate order costs a bounded share of the work. Every expanded, undecided
    /// OR node on the most-proving line, not being widened (`gen_busy`), with candidates not yet children
    /// (k = children < candidates), gets its next candidate as a child once its subtree has used
    /// `o.share` x j^`o.pow` MID calls, j = k - `or_start` + 1 (at least 1): at most one per node per call. The
    /// candidate is activated exactly as `take_work` activates one (its prior from the table, `add_child`,
    /// `backup`), so this only makes the next listed candidate a child earlier: no proof rule or reply accounting
    /// changes. Returns one log line per activation. Off (`o.share` 0): does nothing.
    pub fn effort_widen_with(&mut self, tt: &Table, o: &EffortOpts) -> Vec<String> {
        let mut out = Vec::new();
        if o.share == 0 {
            return out;
        }
        let sc = self.subtree_calls();
        let width = self.width();
        for i in self.most_proving() {
            let n = &self.nodes[i as usize];
            if !n.or || n.state != State::Expanded || n.decided() || n.gen_busy || n.children.len() >= n.cands.len() {
                continue;
            }
            let k = n.children.len();
            let j = (k + 1).saturating_sub(self.o.or_start).max(1) as u64;
            let need = o.share.saturating_mul(j.saturating_pow(o.pow));
            let used = sc[i as usize];
            if used < need {
                continue;
            }
            let (m, nc) = (n.cands[k], n.cands.len());
            let mut q = self.position(i);
            q.make(m as usize);
            let p = prior(tt, &q, self.attacker, width);
            let c = self.add_child(i, m, p);
            self.backup(c, tt);
            out.push(format!("EffortWiden or [{}]: +{} ({}/{nc}) after {used} calls", self.line(i), mv_name(m), k + 1));
            if self.nodes[i as usize].decided() {
                // proven by the new child (the table had its proof): the rest of the line is below a decided node
                break;
            }
        }
        out
    }
}

/// A leaf job's result `r` with the job root's table entry `e` read back after it: (result, pn, dn, universal
/// disproof, how). The table is shared, so the entry may be another worker's: a proof stored meanwhile (by a job
/// on a transposition, or a tree proof) is kept by `Table::put` over this job's disproof or open numbers, and then
/// the leaf is proven by the table (`how::TABLE`). A disproof is universal (the defender wins by force) only when
/// the entry is an every-width disproof (dn 0, `ANYW`); the width tag alone would also match a proof.
pub fn job_result(r: Option<bool>, e: Option<Entry>) -> (Option<bool>, u32, u32, bool, u8) {
    let (pn, dn, w) = e.map_or((1, 1, 0), |e| (e.pn, e.dn, e.width));
    if pn == 0 && r != Some(true) {
        return (Some(true), 0, INF, false, how::TABLE);
    }
    (r, pn, dn, r == Some(false) && dn == 0 && w == ANYW, how::JOB)
}

/// Runs one piece of work outside the tree's lock.
pub fn execute(d: &mut Dfpn, tt: &Table, o: &TreeOpts, att: u8, input: Input, stop: &AtomicBool) -> Outcome {
    let t0 = Instant::now();
    let c0 = d.stats.mid_calls;
    let width = o.job.attacker_width.min(254) as u8;
    match input {
        Input::Eval { mut pos, budget, sibs } => {
            for s in &sibs {
                d.limit = u64::MAX;
                if tree_replay(d, &mut pos, s, o.sib_budget) {
                    return Outcome::Eval { r: Some(true), pn: 0, dn: INF, universal: true, how: how::REPLAY, calls: d.stats.mid_calls - c0, secs: t0.elapsed().as_secs_f64(), interrupted: false };
                }
            }
            // `twin_replay` (off by default): a proven mirror or shift twin's proof, replayed through the cell map
            if d.o.twin_replay {
                d.limit = u64::MAX;
                if let Some(w) = crate::twin::prove_by_twin(d, tt, &mut pos, att, d.o.twin_budget) {
                    let or = pos.to_move == att;
                    (if or { &crate::twin::COUNTERS.or_leaf } else { &crate::twin::COUNTERS.and_leaf }).fetch_add(1, Relaxed);
                    eprintln!("twin replay proved the {} leaf [{}]: {w}", if or { "OR" } else { "AND" }, pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "));
                    return Outcome::Eval { r: Some(true), pn: 0, dn: INF, universal: true, how: how::REPLAY, calls: d.stats.mid_calls - c0, secs: t0.elapsed().as_secs_f64(), interrupted: false };
                }
            }
            d.limit = d.stats.mid_calls + budget;
            // `stone_hint` (off by default): at an OR node reached by a defender reply, the moves of the AND
            // node's pass proof first at the job's attacker nodes
            let last = pos.move_count.checked_sub(1).map(|i| pos.hist[i] as usize);
            d.hint_stone = last.filter(|&c| d.o.stone_hint && pos.to_move == att && pos.board[c] == 3 - att).map(|c| c as u16);
            let r = d.solve(&mut pos);
            d.hint_stone = None;
            let (r, pn, dn, universal, h) = job_result(r, d.entry(&pos));
            let interrupted = r.is_none() && stop.load(Relaxed);
            Outcome::Eval { r, pn, dn, universal, how: h, calls: d.stats.mid_calls - c0, secs: t0.elapsed().as_secs_f64(), interrupted }
        }
        Input::Gen { pos, width: w } => {
            let mut cands = gen_cands(tt, &pos, att, &o.job, w, o.or_engine);
            // `twin_replay`: a proven twin's move first (order only)
            if d.o.twin_replay {
                // `--near-p1` (A1c): the twin's move only where Player 1 may play it (it bypasses the generator)
                if let Some(m) = crate::twin::twin_move(d, tt, &pos, att).filter(|&m| crate::ib::NearP1::at(&pos).is_none_or(|f| f.ok(&pos, m as usize))) {
                    cands.retain(|&c| c != m);
                    cands.insert(0, m);
                    crate::twin::COUNTERS.cands_first.fetch_add(1, Relaxed);
                }
            }
            Outcome::Cands { cands, width: w, secs: t0.elapsed().as_secs_f64() }
        }
        Input::And { pos, force, repro } => {
            let mut t = pos.clone();
            flip_side(&mut t);
            let tp = prior(tt, &t, att, width);
            // table-first (`andx`, off by default): an AND leaf with at most `table_first` replies not proven in the
            // table skips its pass child and goes to the reply stage at once (every reply is still looked up there,
            // proven by a job, or made an explicit child). The one-step pass test still runs (one MID call): a pass
            // position won by continuous fours then gives the stage its template.
            let tf = crate::andx::get().table_first;
            let skip_pass = tf > 0 && !force && !matches!(tp, Prior::Proven(_)) && {
                let mut unproven = 0usize;
                let quiet = ib_quiet(d, &pos);
                for r in sym_replies_q(&pos, quiet) {
                    let mut q = pos.clone();
                    q.make(r as usize);
                    if !matches!(prior(tt, &q, att, width), Prior::Proven(_)) {
                        unproven += 1;
                        if unproven > tf {
                            break;
                        }
                    }
                }
                unproven <= tf
            };
            if !force && !matches!(tp, Prior::Proven(_)) {
                // one df-pn step on the pass position: its continuous-four test (an AND root's own job leaves no
                // entry for its pass position when the attacker wins by continuous fours after it)
                d.limit = d.stats.mid_calls + 1;
                if d.solve(&mut t) != Some(true) && !skip_pass {
                    return Outcome::Pass { prior: prior(tt, &t, att, width) };
                }
            } else if repro && !matches!(tp, Prior::Proven(_) | Prior::Disproved) {
                // the pass child is proven but the table lost the pass proof (it evicts cheap proofs first): a
                // short job finds it again, else every reply becomes explicit
                d.limit = d.stats.mid_calls + o.job_nodes;
                let _ = d.solve(&mut t);
            }
            let r = reply_stage(d, tt, &pos, att, width, o.replay_budget, o.giveup.unwrap_or((12, 3)), stop);
            // other workers' MID calls on this stage (`--par-split`; 0 without it)
            let extra = crate::par::take_extra();
            match r {
                Some((replies, n, cheap, disproved, tpl_ok)) => Outcome::Replies { replies, n, cheap, disproved, tpl_ok, calls: d.stats.mid_calls - c0 + extra, secs: t0.elapsed().as_secs_f64() },
                None => Outcome::Interrupted,
            }
        }
        Input::Twin { targets } => {
            let (mut proven, mut tried) = (Vec::new(), Vec::new());
            for (c, mut q) in targets {
                tried.push(c);
                if stop.load(Relaxed) {
                    continue;
                }
                d.limit = u64::MAX;
                if let Some(w) = crate::twin::prove_by_twin(d, tt, &mut q, att, d.o.twin_budget) {
                    eprintln!("twin sweep proved [{}]: {w}", q.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "));
                    crate::twin::COUNTERS.swept.fetch_add(1, Relaxed);
                    proven.push(c);
                }
            }
            Outcome::Push { proven, tried, calls: d.stats.mid_calls - c0, secs: t0.elapsed().as_secs_f64() }
        }
        Input::Push { tpl, targets } => {
            let (mut proven, mut tried) = (Vec::new(), Vec::new());
            for (c, mut q) in targets {
                tried.push(c);
                if stop.load(Relaxed) {
                    continue;
                }
                d.limit = u64::MAX;
                if tree_replay(d, &mut q, &tpl, o.sib_budget) {
                    proven.push(c);
                }
            }
            Outcome::Push { proven, tried, calls: d.stats.mid_calls - c0, secs: t0.elapsed().as_secs_f64() }
        }
    }
}

/// How a run stops: the shared stop flag (set by the caller at a deadline, or by a worker when the root is
/// decided or nothing is left), and an optional limit on pieces of work started (0: none).
pub struct Ctl<'a> {
    pub stop: &'a AtomicBool,
    pub max_jobs: u64,
    pub log: &'a (dyn Fn(&str) + Sync),
}

/// Runs `threads` workers on the tree until the root is decided, nothing is left to do, the stop flag is set,
/// or `max_jobs` pieces of work have started. With one thread the run is deterministic (for a given table).
pub fn run(tree: &Mutex<Tree>, tt: &Table, threads: usize, ctl: &Ctl) {
    let (att, o) = {
        let t = tree.lock().unwrap();
        (t.attacker, t.o.clone())
    };
    let started = AtomicU64::new(0);
    let working = AtomicUsize::new(0);
    let seq = AtomicU64::new(0);
    // effort-share widening (off unless `--effort-share`), read here in the caller's thread
    let eff = effort_opts();
    if eff.share > 0 {
        (ctl.log)(&format!("effort-share widening: an OR node on the most-proving line gets its next candidate after {} x j^{} MID calls in its subtree (checked every {} pieces of work)", eff.share, eff.pow, eff.every));
    }
    // `--par-*` (par.rs; all off by default): stats, condition-variable wake-ups, log lines written outside the
    // tree lock, shared reply stages, a shared move cache
    let par = crate::par::get();
    let wake = std::sync::Condvar::new();
    let wstats: Mutex<Vec<crate::par::WorkerStats>> = Mutex::new(Vec::new());
    let smoves = (par.moves > 0).then(|| crate::par::SharedMoves::new(par.moves));
    let inflight = crate::par::InFlight::default();
    if par.active() {
        (ctl.log)(&format!("parallel options: {par:?}"));
    }
    let t_run = Instant::now();
    std::thread::scope(|s| {
        for w in 0..threads.max(1) {
            let o = o.clone();
            let (started, working, seq, wake, wstats, smoves, inflight) = (&started, &working, &seq, &wake, &wstats, &smoves, &inflight);
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, move || {
                    let mut d = Dfpn::new(tt, att, o.job.clone());
                    d.stop = Some(ctl.stop);
                    d.smoves = smoves.as_ref();
                    if let Some(b) = o.memo_bits {
                        d.memo_bits = b;
                    }
                    if let Some(g) = o.giveup {
                        d.giveup = g;
                    }
                    let mut st = crate::par::WorkerStats::default();
                    // sibling replays queued after new proofs (their targets are already held)
                    let mut pending: Vec<(u32, Act, Input)> = Vec::new();
                    loop {
                        let job = match pending.pop() {
                            Some(j) => Some(j),
                            None => {
                                if ctl.stop.load(Relaxed) || (ctl.max_jobs > 0 && started.load(Relaxed) >= ctl.max_jobs) {
                                    break;
                                }
                                // `--par-split 2`: a running reply stage's jobs first
                                if par.split == 2 {
                                    if let Some((secs, calls)) = crate::par::help_one(&mut d, tt, ctl.stop) {
                                        st.n[crate::par::HELP] += 1;
                                        st.secs[crate::par::HELP] += secs;
                                        st.calls[crate::par::HELP] += calls;
                                        continue;
                                    }
                                }
                                let tw = Instant::now();
                                let mut t = tree.lock().unwrap();
                                let th = Instant::now();
                                st.wait += (th - tw).as_secs_f64();
                                if t.nodes[0].decided() {
                                    ctl.stop.store(true, Relaxed);
                                    wake.notify_all();
                                    break;
                                }
                                let mut j = t.take_work(tt);
                                if let Some((i, _, input)) = j.as_mut() {
                                    // off the most-proving line (its leaf is held by another worker): counted with
                                    // `--par-stats`, a smaller leaf budget with `--par-spec-shift`
                                    if par.stats || par.spec_shift > 0 {
                                        let off = !t.most_proving().contains(i);
                                        st.spec += off as u64;
                                        if let (true, Input::Eval { budget, .. }) = (off && par.spec_shift > 0, input) {
                                            *budget = (*budget >> par.spec_shift).max(1000);
                                        }
                                    }
                                }
                                if j.is_some() {
                                    started.fetch_add(1, Relaxed);
                                    working.fetch_add(1, Relaxed);
                                    if par.stats {
                                        let k = t.slack(16);
                                        st.slack[k] += 1;
                                    }
                                } else if working.load(Relaxed) == 0 {
                                    // nobody working and nothing to take: the tree has run out of moves to try
                                    (ctl.log)("no work left in the tree");
                                    ctl.stop.store(true, Relaxed);
                                    wake.notify_all();
                                    break;
                                }
                                if j.is_none() {
                                    if par.split == 1 {
                                        drop(t);
                                        st.hold += th.elapsed().as_secs_f64();
                                        if let Some((secs, calls)) = crate::par::help_one(&mut d, tt, ctl.stop) {
                                            st.n[crate::par::HELP] += 1;
                                            st.secs[crate::par::HELP] += secs;
                                            st.calls[crate::par::HELP] += calls;
                                            continue;
                                        }
                                        if !par.wake {
                                            None
                                        } else {
                                            let tn = Instant::now();
                                            let t = tree.lock().unwrap();
                                            drop(wake.wait_timeout(t, Duration::from_millis(500)).unwrap());
                                            st.idle += tn.elapsed().as_secs_f64();
                                            st.naps += 1;
                                            continue;
                                        }
                                    } else if par.wake {
                                        st.hold += th.elapsed().as_secs_f64();
                                        let tn = Instant::now();
                                        drop(wake.wait_timeout(t, Duration::from_millis(500)).unwrap());
                                        st.idle += tn.elapsed().as_secs_f64();
                                        st.naps += 1;
                                        continue;
                                    } else {
                                        drop(t);
                                        st.hold += th.elapsed().as_secs_f64();
                                        None
                                    }
                                } else {
                                    drop(t);
                                    st.hold += th.elapsed().as_secs_f64();
                                    j
                                }
                            }
                        };
                        let Some((i, act, input)) = job else {
                            let tn = Instant::now();
                            std::thread::sleep(Duration::from_millis(50));
                            st.idle += tn.elapsed().as_secs_f64();
                            st.naps += 1;
                            continue;
                        };
                        // `--par-stats`: is another worker's job on this position (a transposition) right now?
                        let fkey = match &input {
                            Input::Eval { pos, .. } | Input::Gen { pos, .. } | Input::And { pos, .. } if par.stats => Some(table_key(pos, att)),
                            _ => None,
                        };
                        if let Some(k) = fkey {
                            st.takes += 1;
                            st.dup += inflight.enter(k) as u64;
                        }
                        let tj = Instant::now();
                        let out = execute(&mut d, tt, &o, att, input, ctl.stop);
                        if let Some(k) = fkey {
                            inflight.leave(k);
                        }
                        let ka = act as usize;
                        st.n[ka] += 1;
                        st.secs[ka] += tj.elapsed().as_secs_f64();
                        st.calls[ka] += match &out {
                            Outcome::Eval { calls, .. } | Outcome::Replies { calls, .. } | Outcome::Push { calls, .. } => *calls,
                            _ => 0,
                        };
                        let proved = matches!(out, Outcome::Eval { r: Some(true), .. } | Outcome::Push { .. });
                        let pushed: Vec<u32> = if let Outcome::Push { proven, .. } = &out { proven.clone() } else { vec![i] };
                        let tw = Instant::now();
                        let mut t = tree.lock().unwrap();
                        let th = Instant::now();
                        st.wait += (th - tw).as_secs_f64();
                        // `--par-log-unlocked`: the lines are written once the lock is released
                        let mut lines: Vec<String> = Vec::new();
                        let mut emit = |l: String| if par.log_unlocked { lines.push(l) } else { (ctl.log)(&l) };
                        let line = t.apply(i, act, out, tt);
                        let k = seq.fetch_add(1, Relaxed) + 1;
                        emit(format!("{k} w{w} {line}"));
                        if eff.share > 0 && k % eff.every.max(1) == 0 && !ctl.stop.load(Relaxed) {
                            for l in t.effort_widen_with(tt, &eff) {
                                emit(format!("{k} w{w} {l}"));
                            }
                        }
                        // `twin_sweep`: open nodes near the root with a proven twin, replayed next
                        if o.job.twin_replay && o.job.twin_sweep > 0 && k % 32 == 0 && !ctl.stop.load(Relaxed) {
                            if let Some(inp) = t.twin_targets(&d, tt, o.job.twin_sweep) {
                                pending.push((0, Act::Twin, inp));
                            }
                        }
                        // new proofs: replay each into its nearest open siblings next
                        if proved && !ctl.stop.load(Relaxed) {
                            for c in pushed {
                                if let Some(inp) = t.push_targets(c) {
                                    pending.push((c, Act::Push, inp));
                                }
                            }
                        }
                        drop(t);
                        st.hold += th.elapsed().as_secs_f64();
                        for l in lines {
                            (ctl.log)(&l);
                        }
                        if par.wake {
                            wake.notify_all();
                        }
                        if pending.is_empty() {
                            working.fetch_sub(1, Relaxed);
                        }
                    }
                    // this worker's wide-node bookkeeping counters (docs/lab/widenode.md)
                    (ctl.log)(&format!("w{w} {} MID calls; {}", d.stats.mid_calls, d.stats.wide_text()));
                    if crate::ib::get().profile {
                        (ctl.log)(&format!("w{w} {}", d.stats.ib_profile_text()));
                    }
                    st.owner_wait = crate::par::take_owner_wait();
                    wstats.lock().unwrap().push(st);
                    if o.job.rzs > 0 {
                        // the RZS counters of this worker's jobs (`--rzs`, `--rzs-census`)
                        let s = &d.stats;
                        eprintln!(
                            "rzs worker {w}: MID calls {}, replay steps {}; pass proofs by kind {:?}; quiet nodes zoned {:?}; open at classified pass stages {:?} (with a zone {:?}), covered {:?}; replay steps covered {:?}, covered replays proven/tried {:?}; census walk steps {}; transfers {} of {} (pass stages {}, from zones with a quiet layer {}), tries without a zone by why {:?}, missing entries met by cause {:?} (pass proofs {:?}), shared transfer zones read {}, survey zones by layers 0/1/2/3+ without/with capture nodes {:?}, zone walks {} found {} steps {}",
                            s.mid_calls, s.sim_nodes, s.rzs_kind, s.rzs_quiet, s.rzs_open, s.rzs_zoned_open, s.rzs_cov, s.rzs_steps, s.rzs_rep, s.rzs_walk_steps, s.transfer_hits, s.transfer_tries, s.pass_transfers, s.rzs_layered, s.rzs_nozone, s.rzs_miss, s.rzs_miss_kind, s.rzs_shared_hits, s.rzs_survey, s.zone_walks, s.zone_found, s.zone_steps
                        );
                    }
                })
                .expect("spawn worker");
        }
    });
    if par.stats {
        for l in crate::par::report(&wstats.into_inner().unwrap(), t_run.elapsed().as_secs_f64(), smoves.as_ref()) {
            (ctl.log)(&l);
        }
    }
}

/// Settings of `verify`'s independent checker.
#[derive(Clone, Debug)]
pub struct CheckOpts {
    /// df-pn settings of the checker (zone-free, no pass proofs, fours-only continuous fours: see
    /// `CheckOpts::new`); `opts.capture_threats` also sets the solver of `verify`'s own continuous-four test
    pub opts: ProveOpts,
    pub nodes: u64,
    pub vcf_nodes: u64,
    pub table_bytes: usize,
    pub threads: usize,
    /// progress lines on stderr (positions checked, and each one not re-proved as it happens)
    pub progress: bool,
    /// when not empty, the checker gets only the positions with these labels (the lines `verify` prints): a second
    /// pass with a larger budget over the positions an earlier pass did not re-prove. The tree walk is unchanged.
    pub only: Vec<String>,
    /// the prover's proofs (`--unfold-proofs`), read-only, as attacker move hints: a position the checker does not
    /// re-prove directly is then checked as an explicit proof tree along the prover's moves (unfold.rs). None: off
    pub hints: Option<crate::unfold::Hints>,
    /// the unfolding's plies, its positions per task (over the cap the task fails), and the checker's budget per
    /// unfolded position (MID calls)
    pub unfold_depth: usize,
    pub unfold_max: usize,
    pub unfold_nodes: u64,
}

impl CheckOpts {
    /// The zone-free checker, with the fours-only continuous-four solver (`capture_threats` and `capture_opens`
    /// off), so that it does not share the jobs' capture-threat VCF: a capture-threat win is re-proved by the
    /// full-width search (more budget on capture-win lines).
    pub fn new(width: usize, widen: usize, nodes: u64) -> CheckOpts {
        let opts = ProveOpts {
            attacker_width: width,
            widen_step: widen,
            hidden_cands: if widen > 0 { 8 } else { 0 },
            max_depth: 60,
            pass_proofs: false,
            simulate: false,
            no_zone: true,
            probe_nodes: 5000,
            hidden_nodes: 800,
            capture_threats: false,
            capture_opens: false,
            ..Default::default()
        };
        CheckOpts { opts, nodes, vcf_nodes: 100_000, table_bytes: 64 << 20, threads: 1, progress: false, only: Vec::new(), hints: None, unfold_depth: 0, unfold_max: 0, unfold_nodes: 0 }
    }
}

/// What `verify` found.
#[derive(Clone, Debug, Default)]
pub struct Check {
    pub root_proven: bool,
    /// tree-proven OR and AND nodes walked, and AND leaves (proven by a job or replay) whose replies were checked
    pub or_nodes: usize,
    pub and_nodes: usize,
    /// legal replies at those AND nodes (no symmetry reduction), the ones that are explicit children (checked in
    /// turn), and the ones the defender wins at once with (a hole)
    pub replies: usize,
    pub by_tree: usize,
    pub refuted: Vec<String>,
    /// positions given to the checker (replies not explicit, and OR leaves), and how many it re-proved
    pub checked: usize,
    pub confirmed: usize,
    /// not re-proved within the checker's budget (not necessarily a hole), or not a proof in the tree itself
    /// (an unproven or illegal child, a tree proof without a proven child)
    pub unconfirmed: Vec<String>,
    /// proof nodes where the attacker has already won (five or five captures): nothing to check
    pub immediate: usize,
    /// the checker's MID calls: the direct re-proofs, and the unfolding's (`--unfold-proofs`); positions the
    /// unfolding confirmed after the direct check failed
    pub direct_mid: u64,
    pub unfold_mid: u64,
    pub by_unfold: usize,
}

impl Check {
    /// The proof holds: the node is proven, nothing refuted or left unconfirmed, and the checker re-proved every
    /// position it was given.
    pub fn verified(&self) -> bool {
        self.root_proven && self.refuted.is_empty() && self.unconfirmed.is_empty() && self.confirmed == self.checked
    }
}

impl Tree {
    /// Re-checks a proven tree with the zone-free checker: at every AND node in the proof (tree-proven, or a leaf
    /// proven by a job, the table or a replay), every legal reply (no symmetry reduction) must be either an
    /// explicit child (checked in turn) or re-proved independently; an OR leaf proof is re-proved as a whole. The
    /// checker's continuous-four solver is `c.opts`' (fours-only from `CheckOpts::new`).
    pub fn verify(&self, c: &CheckOpts) -> Check {
        self.verify_at(0, c)
    }

    /// `verify` for the subtree at node `i` (a proven part of an open tree); `root_proven` then says whether
    /// node `i` is proven.
    pub fn verify_at(&self, i: u32, c: &CheckOpts) -> Check {
        // hygiene: the checker's df-pn reads the infinite-board options process-wide (`ib::get`), so under them it
        // would check under the same assumptions (dfpn-tree --verify refuses them with a message first)
        assert!(!crate::ib::get().active(), "the zone-free checker does not run under infinite-board options (--near, --lattice-sym, --box, --near-p1): hygiene::refuse_ib_flags");
        let mut ch = Check { root_proven: self.nodes[i as usize].pn == 0, ..Default::default() };
        if !ch.root_proven {
            return ch;
        }
        let mut tasks: Vec<(Position, String)> = Vec::new();
        self.collect(i, &mut tasks, &mut ch);
        if !c.only.is_empty() {
            tasks.retain(|t| c.only.iter().any(|l| l == &t.1));
        }
        ch.checked = tasks.len();
        let att = self.attacker;
        let next = AtomicUsize::new(0);
        let done = AtomicUsize::new(0);
        let failed = AtomicUsize::new(0);
        let direct_mid = std::sync::atomic::AtomicU64::new(0);
        let unfold_mid = std::sync::atomic::AtomicU64::new(0);
        let by_unfold = AtomicUsize::new(0);
        let t0 = std::time::Instant::now();
        if c.progress {
            eprintln!(
                "verify: {} OR and {} AND nodes in the proof, {} replies ({} explicit); {} positions for the checker on {} threads",
                ch.or_nodes,
                ch.and_nodes,
                ch.replies,
                ch.by_tree,
                tasks.len(),
                c.threads.max(1)
            );
        }
        let results: Mutex<Vec<(bool, String)>> = Mutex::new(Vec::new());
        std::thread::scope(|s| {
            for _ in 0..c.threads.max(1) {
                std::thread::Builder::new()
                    .stack_size(256 << 20)
                    .spawn_scoped(s, || {
                        let own = Table::with_bytes(c.table_bytes);
                        loop {
                            let k = next.fetch_add(1, Relaxed);
                            if k >= tasks.len() {
                                break;
                            }
                            let mut q = tasks[k].0.clone();
                            let mut vcf = Vcf::new(c.vcf_nodes).with_capture_threats(c.opts.capture_threats).with_capture_opens(c.opts.capture_opens);
                            let ok = q.winner == att || (q.to_move == att && q.winning_move(att).is_some()) || (q.to_move == att && vcf.solve(&mut q, 10).is_some()) || {
                                let mut d = Dfpn::new(&own, att, c.opts.clone());
                                d.limit = c.nodes;
                                let r = d.solve(&mut q) == Some(true);
                                direct_mid.fetch_add(d.stats.mid_calls, Relaxed);
                                r
                            };
                            let direct_ok = ok;
                            // not re-proved directly: unfolded along the prover's moves (`--unfold-proofs`), every
                            // reply at every defender node, every leaf re-proved by this checker (unfold.rs)
                            let ok = ok || match &c.hints {
                                Some(h) if q.winner == 0 => {
                                    let tu = std::time::Instant::now();
                                    let mut u = crate::unfold::Unfold::new(att, c, &own, h);
                                    if c.progress {
                                        (u.progress_secs, u.label) = (600.0, tasks[k].1.clone());
                                    }
                                    let r = u.check(&mut tasks[k].0.clone(), c.unfold_depth, None);
                                    unfold_mid.fetch_add(u.calls(), Relaxed);
                                    if c.progress {
                                        eprintln!(
                                            "verify: unfolded: {}, {} positions, depth {}: {} ({} leaves, {} moves from the prover's VCF, {} checker calls, {:.0} s; at {:.0} s){}",
                                            tasks[k].1,
                                            u.positions,
                                            u.deepest,
                                            if r { "confirmed" } else { "not confirmed" },
                                            u.leaves,
                                            u.vcf_hints,
                                            u.calls(),
                                            tu.elapsed().as_secs_f64(),
                                            t0.elapsed().as_secs_f64(),
                                            u.fail.as_ref().map_or(String::new(), |f| format!(": {f}"))
                                        );
                                    }
                                    r
                                }
                                _ => false,
                            };
                            if ok && !direct_ok {
                                by_unfold.fetch_add(1, Relaxed);
                            }
                            if c.progress {
                                if !ok {
                                    failed.fetch_add(1, Relaxed);
                                    eprintln!("verify: not re-proved within the budget: {}", tasks[k].1);
                                }
                                let d = done.fetch_add(1, Relaxed) + 1;
                                if d % 2000 == 0 || d == tasks.len() {
                                    eprintln!(
                                        "verify: {d}/{} positions checked, {} not re-proved, {:.0} s",
                                        tasks.len(),
                                        failed.load(Relaxed),
                                        t0.elapsed().as_secs_f64()
                                    );
                                }
                            }
                            results.lock().unwrap().push((ok, tasks[k].1.clone()));
                        }
                    })
                    .expect("spawn checker");
            }
        });
        ch.direct_mid = direct_mid.into_inner();
        ch.unfold_mid = unfold_mid.into_inner();
        ch.by_unfold = by_unfold.into_inner();
        for (ok, l) in results.into_inner().unwrap() {
            if ok {
                ch.confirmed += 1;
            } else {
                ch.unconfirmed.push(l);
            }
        }
        ch.unconfirmed.sort();
        ch
    }

    fn collect(&self, i: u32, tasks: &mut Vec<(Position, String)>, ch: &mut Check) {
        let n = &self.nodes[i as usize];
        if n.pn != 0 {
            ch.unconfirmed.push(format!("{} (not proven in the tree)", self.line(i)));
            return;
        }
        let pos = self.position(i);
        let att = self.attacker;
        if pos.winner != 0 {
            // the game is over here: won (nothing to check) or lost
            if pos.winner == att {
                ch.immediate += 1;
            } else {
                ch.refuted.push(format!("{} (the defender has won)", self.line(i)));
            }
            return;
        }
        if n.or != (pos.to_move == att) {
            ch.unconfirmed.push(format!("{} (the tree has the wrong side to move)", self.line(i)));
            return;
        }
        if n.how == how::TREE && n.or {
            ch.or_nodes += 1;
            match n.children.iter().copied().find(|&c| self.nodes[c as usize].pn == 0) {
                Some(c) if pos.is_legal(self.nodes[c as usize].mv as usize) => self.collect(c, tasks, ch),
                Some(c) => ch.unconfirmed.push(format!("{} (illegal move in the tree)", self.line(c))),
                None => ch.unconfirmed.push(format!("{} (proven through children, but no child is proven)", self.line(i))),
            }
        } else if n.how == how::TREE || !n.or {
            // an AND node: through the tree, or a leaf proof checked reply by reply
            ch.and_nodes += 1;
            let def = 3 - att;
            let mut kids: Vec<(u64, u32)> = Vec::new();
            if n.how == how::TREE {
                for &c in &n.children {
                    let m = self.nodes[c as usize].mv as usize;
                    if !pos.is_legal(m) {
                        // not matched to any reply: the replies it was meant to cover go to the checker
                        ch.unconfirmed.push(format!("{} (illegal move in the tree)", self.line(c)));
                        continue;
                    }
                    let mut q = pos.clone();
                    q.make(m);
                    kids.push((q.canon_key(), c));
                }
            }
            let mut seen: Vec<u32> = Vec::new();
            for r in pos.legal_moves() {
                ch.replies += 1;
                let mut q = pos.clone();
                q.make(r);
                if q.winner == def {
                    ch.refuted.push(format!("{} {}", self.line(i), cell_name(r)));
                    continue;
                }
                let k = q.canon_key();
                if let Some(&(_, c)) = kids.iter().find(|x| x.0 == k) {
                    ch.by_tree += 1;
                    if !seen.contains(&c) {
                        seen.push(c);
                        self.collect(c, tasks, ch);
                    }
                    continue;
                }
                tasks.push((q, format!("{} {}", self.line(i), cell_name(r))));
            }
        } else {
            // an OR leaf proof
            tasks.push((pos, self.line(i)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A job's disproof (or open result) read back over a proof another worker stored meanwhile: the leaf is
    /// proven by the table, never a universal disproof (the width tag of a proof is `ANYW` too).
    #[test]
    fn job_result_reads_a_concurrent_proof() {
        let proof = Entry { pn: 0, dn: INF, best: NOMOVE, width: ANYW, work: 9 };
        for r in [Some(false), None] {
            assert_eq!(job_result(r, Some(proof)), (Some(true), 0, INF, false, how::TABLE));
        }
        assert_eq!(job_result(Some(true), Some(proof)), (Some(true), 0, INF, false, how::JOB));
        // an every-width disproof is universal; one within the width is not
        let dis = Entry { pn: INF, dn: 0, best: NOMOVE, width: ANYW, work: 1 };
        assert_eq!(job_result(Some(false), Some(dis)), (Some(false), INF, 0, true, how::JOB));
        assert_eq!(job_result(Some(false), Some(Entry { width: 10, ..dis })), (Some(false), INF, 0, false, how::JOB));
        // open numbers of every width are not a disproof
        let open = Entry { pn: 7, dn: 3, best: NOMOVE, width: ANYW, work: 1 };
        assert_eq!(job_result(None, Some(open)), (None, 7, 3, false, how::JOB));
        assert_eq!(job_result(None, None), (None, 1, 1, false, how::JOB));
    }

    /// A tree takes only certified job modes: VCT zones (`threat_mode`) and proof transfer are refused, for a new
    /// tree and for one read from a file.
    #[test]
    fn trees_refuse_uncertified_job_modes() {
        let root = [CENTER];
        let text = Tree::new(&root, false, 1, TreeOpts::default()).unwrap().to_text();
        assert!(Tree::from_text(&text, TreeOpts::default()).is_ok());
        for (threat, transfer) in [(true, 0u8), (false, 1), (false, 2)] {
            let mut o = TreeOpts::default();
            o.job.threat_mode = threat;
            o.job.zone_transfer = transfer;
            assert!(Tree::new(&root, false, 1, o.clone()).is_err(), "{threat} {transfer}");
            assert!(Tree::from_text(&text, o).is_err(), "{threat} {transfer}");
        }
        // the RZS exploration mode: its own engine line, so neither kind of tree resumes as the other
        let mut o = TreeOpts::default();
        o.job.zone_transfer = 2;
        o.job.rzs = 1;
        let rtext = Tree::new(&root, false, 1, o.clone()).unwrap().to_text();
        assert!(rtext.contains("+rzs-explore"));
        assert!(Tree::from_text(&rtext, o.clone()).is_ok());
        assert!(Tree::from_text(&text, o).is_err());
        assert!(Tree::from_text(&rtext, TreeOpts::default()).is_err());
    }
}
