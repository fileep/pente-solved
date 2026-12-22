//! Depth-first proof-number search (df-pn, Nagai 2002) over a large shared transposition table.
//!
//! The best-first prover (prove.rs) keeps its whole tree in memory and stops when it is full. df-pn keeps only
//! the current path; everything else lives in a lossy table of proof and disproof numbers, so a search can run
//! for hours in a fixed amount of memory, and many threads (one per opening reply) share what they learn.
//!
//! The positions, tests and move lists are the prover's (strict mode: the defender's moves are narrowed only by
//! continuous-four wins after a pass, plus every counter-threat and capture, so every proof is sound), with:
//! * the 1+epsilon trick (Pawlewicz and Lew) against thrashing between siblings;
//! * pass proofs: at a defender node with no attacker threat, the pass position is solved first and its proof,
//!   read back from the table, is replayed against every real reply ("simulation"; every replayed step is
//!   re-checked, and replayed proofs are written to the table as real proofs);
//! * proof transfer (`zone`, `ProveOpts::zone_transfer`): a reply, or a replayed position, that differs from its
//!   template only by defender stones whose lines the template's (tactical) proof never touches is proven by
//!   that proof as it stands, without walking it;
//! * width-tagged entries: a disproof found with the attacker restricted to its best k moves only holds for that
//!   k, so it is ignored by a search with another width. Proofs hold for every width.
//! * must defend: at an attacker node where the defender would win by continuous fours after an attacker pass,
//!   the attacker's candidates are that win's zone plus the attacker's global counters (the rest lose at once).
//!   Optionally captures, pair saves and the pass template's best move are kept past the width. Restricting or
//!   adding attacker moves never makes a proof unsound.
//! * B14 (`ProveOpts::b14`, off by default): at a zone node, more continuous-four wins after the pass, found with
//!   the attacker kept off the cells the defender's list holds so far; the list becomes the intersection of the
//!   wins' zones plus the global counters (a defender move outside it is outside one win's zone and the
//!   counters, so that win still works: the zone lemma every zone node relies on). An empty list proves the node.
//!
//! Best moves are stored in the canonical orientation, so a symmetric transposition reads them correctly.

use crate::board::*;
use crate::eval::move_score;
use crate::prove::ProveOpts;
use crate::threat::{QK_B14, QK_HIDDEN, QK_MUSTDEF, QK_PASS, QK_TERM_AND, QK_TERM_OR, Vcf, Vct, flip_side, global_counters, threat_answers};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

pub mod zone;
#[cfg(feature = "labels")]
pub mod labels;
mod slots;
#[cfg(feature = "tt16")]
use slots::Compact;
pub use slots::set_large_pages;
use slots::{Layout, Slots, Wide};

pub const INF: u32 = u32::MAX / 4;
/// how `frontier` reports a pass
pub const PASS_CELL: usize = usize::MAX;
pub const NOMOVE: u16 = u16::MAX;
/// width tag of results that hold for every width (wins at once, continuous-four wins, proofs)
const ANYW: u8 = 255;
/// width tag of proofs reloaded from a format 2 (or older) proofs file: their descendants were not saved, so they
/// can answer "proven" but cannot be replayed as templates (except as move hints, `ProveOpts::loaded_hints`: the
/// replay re-checks every step, so a hole only fails). Format 3 files hold every proof, and their proofs load as
/// ordinary ones.
pub const LOADED: u8 = 254;
/// width tag of proofs made by proof transfer (`zone`): proven, but the tree is the template's, so the table holds
/// only the first move; the zone memo (`Dfpn::tzones`) is the only record of why it is proven. Replays and zone
/// walks do not walk below it, and tools that re-verify proofs by walking best moves must treat it as a leaf
pub const TRANSFERRED: u8 = 253;

#[derive(Clone, Copy, Debug, Default)]
pub struct Entry {
    pub pn: u32,
    pub dn: u32,
    /// best move (canonical orientation) of a proven attacker node, else NOMOVE
    pub best: u16,
    pub width: u8,
    /// search effort below this entry (MID calls, saturating), for replacement
    pub work: u32,
}

/// Table keys of searches where Player 2 attacks carry this salt (Player 1: none). A proof or disproof says who
/// wins for one attacker only, and one table can hold searches for both: the benches share a table across
/// positions with either side to move, and proof files are reloaded into later runs.
pub const ATTACKER2_SALT: u64 = 0x6a09_e667_f3bc_c909;

pub fn attacker_salt(attacker: u8) -> u64 {
    if attacker == 2 { ATTACKER2_SALT } else { 0 }
}

/// The key of `pos` in a `Table` for a search with this attacker. Every read and write of a df-pn entry uses it
/// (`Dfpn` does so through its `TableView`); a raw `canon_key()` is a table key only for attacker 1.
pub fn table_key(pos: &Position, attacker: u8) -> u64 {
    pos.tkey() ^ attacker_salt(attacker)
}

#[inline]
fn fmix64(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^ (h >> 33)
}

/// What a slot's first word holds besides the key. It is a bijection of d1 for a fixed d2 and of d2 for a fixed
/// d1, and pseudo-random otherwise, so a slot torn between two writes (the key word of one, a data word of the
/// other) fails the key check. (A plain key ^ d1 ^ d2 accepted the data of another position whenever the two
/// entries had equal d1 ^ d2.)
#[inline]
fn slot_check(d1: u64, d2: u64) -> u64 {
    fmix64(d1 ^ fmix64(d2 ^ 0x2545_f491_4f6c_dd1d))
}

/// Proof files, format 2: this magic, then 10-byte records (table key, best move), little-endian. The keys carry
/// the attacker salt. Format 1 files had no header and unsalted keys. Only searched proofs were saved, so a
/// reloaded one is tagged `LOADED` (no tree below it to replay).
const PROOFS_MAGIC: &[u8; 8] = b"PNPROOF\x02";
/// Format 3 (`save_proofs_with`): this magic; an 8-byte header (the proof epoch, u32: `PROOF_EPOCH`, or
/// `UNKNOWN_EPOCH` from a table that was loaded with proofs of another epoch; flags, u8:
/// `PROOFS_COMPLETE`, `PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`; the rules, u8: `RULES_*`, `RULES_UNKNOWN` from a
/// table that was loaded with proofs of unrecorded or other rules; the mode tag, u16: the run's infinite-board
/// mode and the taint of everything loaded into the table, `hygiene` (zero in files written before mode tags:
/// untagged)); 15-byte records (salted table key, best move, work, width tag); a trailer of the record count and a checksum of the header and the records. A file whose
/// size, trailer or records do not check out (truncated, corrupted, a record that is not a proof or whose best
/// move is off the board) is refused whole. A complete file (every proof of the saving table, the cheap ones
/// included) loads as the proofs it holds (`ANYW`, replayable; `LOADED` ones stay `LOADED`); a partial one (a
/// `min_work`, or the size cap left proofs out) loads tagged `LOADED`, as format 2 does, since its proofs' trees
/// have holes.
const PROOFS_MAGIC3: &[u8; 8] = b"PNPROOF\x03";
const HEAD3: usize = 8;
const REC3: usize = 15;
/// format 3 header flag: the file holds every proof the saving table held
const PROOFS_COMPLETE: u8 = 1;
/// Format 3 header flags of proofs from modes whose soundness is not certified (`Table::mark_uncertified`): the
/// saving table held proofs made by proof transfer (`ProveOpts::zone_transfer`: the lemma's long checks have not
/// run on the merged build), or proofs whose defender lists came from VCT zones (`ProveOpts::threat_mode`, see
/// `threat::VCT_ZONE_WARNING`), or proofs loaded from a file with these flags. Once saved, such a proof is an
/// ordinary record (a transferred one a `LOADED` one), and so is every proof made on top of it, so the file as a
/// whole carries the mark: `load_proofs_with` refuses it unless `LoadOpts::uncertified`, and a table that loads it
/// passes the flags on to its own files. (The format 3 readers before these flags refuse such a file too: they
/// reject unknown header flags.)
pub const PROOFS_TRANSFER: u8 = 2;
pub const PROOFS_VCT_ZONES: u8 = 4;
/// proofs resting on Gomoku mode (`ProveOpts::gomoku`: threat-space wins and zones where no capture can take part)
pub const PROOFS_GOMOKU: u8 = 8;
pub const PROOFS_UNCERTIFIED: u8 = PROOFS_TRANSFER | PROOFS_VCT_ZONES | PROOFS_GOMOKU;
/// The uncertified modes named by flags `f` (`PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`), for messages.
pub fn uncertified_names(f: u8) -> String {
    let mut v = Vec::new();
    if f & PROOFS_TRANSFER != 0 {
        v.push("proof transfer, --zone-transfer");
    }
    if f & PROOFS_VCT_ZONES != 0 {
        v.push("VCT zones, --threat");
    }
    if f & PROOFS_GOMOKU != 0 {
        v.push("Gomoku mode, --gomoku");
    }
    v.join("; ")
}
/// The prover's proof epoch, recorded in every format 3 proofs file; `load_proofs` refuses a file of another
/// epoch, or one with none (formats 1 and 2), unless `LoadOpts::any_epoch`. Bump it with every change that could
/// make an earlier proof wrong: a soundness fix in the defender's move sets, the zones, the threat solvers, the
/// terminal tests or the replay checks. A change that keeps every old proof a real win (a faster search, a new
/// attacker heuristic) does not need it. Epoch 1: proofs made after the capture-flank VCF zone fix (78a7507, on
/// master from 8f2b0f2).
/// Epoch 2: the merge of capture threats in VCF/VCT and df-pn's capture-win forced nodes (new VCF wins, zones and
/// defender move sets), proof transfer by relevance zones (`TRANSFERRED` proofs) and the replay changes that came
/// with it. `ptree::ENGINE_EPOCH` (the job-level tree's files) must change with it; a compile-time check there
/// says so.
pub const PROOF_EPOCH: u32 = 2;
/// the epoch a table saves once it holds proofs of another epoch or of none (mixed): no prover takes it as its own
pub const UNKNOWN_EPOCH: u32 = 0;
/// the rules a format 3 file's proofs were made under (they differ only at the third stone, but a proof of a
/// two-stone position under one does not hold under the other): not recorded, free, tournament
pub const RULES_UNKNOWN: u8 = 0;
pub const RULES_FREE: u8 = 1;
pub const RULES_TOURNAMENT: u8 = 2;
fn rules_byte(tournament: Option<bool>) -> u8 {
    match tournament {
        None => RULES_UNKNOWN,
        Some(false) => RULES_FREE,
        Some(true) => RULES_TOURNAMENT,
    }
}
fn rules_name(r: u8) -> &'static str {
    match r {
        RULES_FREE => "free",
        RULES_TOURNAMENT => "tournament",
        _ => "unrecorded",
    }
}

/// `Table::save_proofs_with` settings.
#[derive(Clone, Copy, Debug)]
pub struct SaveOpts {
    /// proofs of less work are left out (a `min_work` above 0 makes the file partial)
    pub min_work: u32,
    /// at most this many records; past it the proofs of least work are left out (and the file is partial)
    pub max: usize,
    /// the rules of the run, recorded in the header (None: not recorded)
    pub tournament: Option<bool>,
}

impl Default for SaveOpts {
    fn default() -> SaveOpts {
        SaveOpts { min_work: 0, max: usize::MAX, tournament: None }
    }
}

/// What `Table::save_proofs_with` wrote.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProofsSaved {
    pub saved: usize,
    /// proofs with at least `min_work` (more than `saved` when the cap bit)
    pub eligible: usize,
    /// every proof of the table is in the file (it reloads replayable)
    pub complete: bool,
    /// the uncertified-mode flags the file records (`PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`; 0: none)
    pub uncertified: u8,
    pub bytes: u64,
    /// the mode tag the file records (`hygiene`: `Table::save_mode`)
    pub mode: u16,
}

/// `Table::load_proofs_with` settings.
#[derive(Clone, Copy, Debug, Default)]
pub struct LoadOpts {
    /// the rules of this run: a file recorded under the other rules is refused (None: not checked)
    pub tournament: Option<bool>,
    /// load a file of another proof epoch, or with none (formats 1 and 2). Only for proofs known to be still
    /// valid: an epoch is bumped by soundness fixes. The table then saves `UNKNOWN_EPOCH`.
    pub any_epoch: bool,
    /// take the file's proofs as made by this proof epoch, whatever it records (format 2 records none): for a
    /// file the user knows a prover of that epoch wrote. Assumed `PROOF_EPOCH`, the file loads without
    /// `any_epoch` and the table keeps saving `PROOF_EPOCH`; any other assumed epoch counts as another epoch.
    pub assume_epoch: Option<u32>,
    /// load a file marked as holding proofs of uncertified modes (`PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`); the
    /// table then carries the same marks into its own files. Not implied by `any_epoch`.
    pub uncertified: bool,
    /// a table of move hints only (`unfold::Hints::load_table`: never saved, never a verdict): the hygiene gate's
    /// deny (whitelist, non-strict tags, key family) is skipped; the file's taint is still noted
    pub hints_only: bool,
}

/// What a proofs file said about itself, and what loading it did.
#[derive(Clone, Copy, Debug, Default)]
pub struct ProofsLoaded {
    pub format: u8,
    /// format 3: the proof epoch of the prover that saved it
    pub epoch: Option<u32>,
    /// `LoadOpts::assume_epoch`, when it was given
    pub assumed_epoch: Option<u32>,
    pub rules: u8,
    /// format 3 and complete: the proofs load replayable; otherwise they load tagged `LOADED`
    pub complete: bool,
    /// format 3: the file's uncertified-mode flags (`PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`; 0: none)
    pub uncertified: u8,
    /// records in the file
    pub records: usize,
    /// records put into the table and found there afterwards
    pub stored: usize,
    /// records whose position the table held as proven already (it keeps its entry, except that a `LOADED` or
    /// `TRANSFERRED` one, which has no tree in the table, gives way to a replayable record)
    pub known: usize,
    /// records the replacement did not keep (their buckets held more valuable entries)
    pub dropped: usize,
    /// format 3: the file's mode tag (`hygiene`; None: untagged, as every format 1 and 2 file)
    pub mode: Option<u16>,
    /// the hygiene gate's decision (whitelisted, admitted by `--allow-nonstrict-inputs`, the taint it brought)
    pub admit: crate::hygiene::Admit,
}

impl std::fmt::Display for ProofsLoaded {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let mut ep = match self.epoch {
            None => "no proof epoch".to_string(),
            Some(UNKNOWN_EPOCH) => "proof epoch 0 (mixed or unknown)".to_string(),
            Some(e) => format!("proof epoch {e}"),
        };
        if let Some(a) = self.assumed_epoch {
            ep += &format!(" (taken as epoch {a}: --proofs-assume-epoch)");
        }
        let how = if self.complete { "complete, replayable" } else { "partial or old: proofs tagged LOADED, not replayed as templates (except as move hints in dfpn-tree jobs)" };
        let unc = if self.uncertified != 0 { format!(", UNCERTIFIED ({})", uncertified_names(self.uncertified)) } else { String::new() };
        write!(
            f,
            "format {}, {ep}, {} rule, {how}{unc}: {} records, {} stored, {} already proven here, {} not kept by the replacement, {}",
            self.format,
            rules_name(self.rules),
            self.records,
            self.stored,
            self.known,
            self.dropped,
            crate::hygiene::admit_text(self.mode, &self.admit)
        )
    }
}

/// A best move as a file holds it must be a cell of the board or none. Cells are padded indices (`board::idx`,
/// 0..SIZE with a border of `OFF` cells), so a range check on 0..N*N would refuse most real moves and pass
/// border cells.
fn valid_best(b: u16) -> bool {
    b == NOMOVE || ((b as usize) < SIZE && tables().on[b as usize])
}

/// Opens a proofs file for loading. On Windows other processes may read it meanwhile but not write, delete or
/// rename over it, so both passes of `load_proofs_with` read the same bytes; elsewhere the one handle keeps the
/// file a rename replaces, and the second pass checks the checksum again.
fn open_for_load(path: &str) -> std::io::Result<std::fs::File> {
    let mut o = std::fs::OpenOptions::new();
    o.read(true);
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // FILE_SHARE_READ only
        o.share_mode(1);
    }
    o.open(path)
}

/// Work buckets of the table counters and census: 0, 1, 2-15, 16-255, 256-4095, 4096 and more.
pub const WORK_BUCKETS: usize = 6;
pub fn work_bucket(w: u32) -> usize {
    match w {
        0 => 0,
        1 => 1,
        2..=15 => 2,
        16..=255 => 3,
        256..=4095 => 4,
        _ => 5,
    }
}
/// entry kinds of the counters and census: 0 proof, 1 disproof, 2 open
fn kind_of(e: &Entry) -> usize {
    if e.pn == 0 {
        0
    } else if e.dn == 0 {
        1
    } else {
        2
    }
}

/// What `Table::put` did, counted when the table's counters are on (`enable_counters`). Kinds: proofs,
/// disproofs, open entries.
#[derive(Clone, Copy, Debug, Default)]
pub struct TableCounts {
    pub puts: u64,
    /// stored in an empty slot
    pub empty: u64,
    /// the same position's entry rewritten
    pub same: u64,
    /// a proof rewritten by a proof of the same position
    pub proof_rewrites: u64,
    /// a non-proof refused over the same position's proof
    pub proof_kept: u64,
    /// another position's entry replaced, by its kind and work bucket
    pub evicted: [[u64; WORK_BUCKETS]; 3],
    /// new entries not stored because the bucket held more valuable ones, by kind and work bucket
    pub dropped: [[u64; WORK_BUCKETS]; 3],
}

impl TableCounts {
    pub fn add(&mut self, o: &TableCounts) {
        self.puts += o.puts;
        self.empty += o.empty;
        self.same += o.same;
        self.proof_rewrites += o.proof_rewrites;
        self.proof_kept += o.proof_kept;
        for k in 0..3 {
            for b in 0..WORK_BUCKETS {
                self.evicted[k][b] += o.evicted[k][b];
                self.dropped[k][b] += o.dropped[k][b];
            }
        }
    }
}

impl std::fmt::Display for TableCounts {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let sum = |a: &[u64; WORK_BUCKETS]| a.iter().sum::<u64>();
        write!(
            f,
            "{} stores: {} into empty slots, {} rewrites ({} proof by proof, {} non-proofs refused over a proof); evicted proofs {} {:?}, disproofs {} {:?}, open {} {:?}; dropped proofs {} {:?}, disproofs {} {:?}, open {} {:?} (by work 0/1/2-15/16-255/256-4095/4096+)",
            self.puts,
            self.empty,
            self.same,
            self.proof_rewrites,
            self.proof_kept,
            sum(&self.evicted[0]),
            self.evicted[0],
            sum(&self.evicted[1]),
            self.evicted[1],
            sum(&self.evicted[2]),
            self.evicted[2],
            sum(&self.dropped[0]),
            self.dropped[0],
            sum(&self.dropped[1]),
            self.dropped[1],
            sum(&self.dropped[2]),
            self.dropped[2]
        )
    }
}

/// Entries of a sample of the table by kind (proofs, disproofs, open) and work bucket (`Table::census_detail`).
#[derive(Clone, Copy, Debug, Default)]
pub struct Census {
    pub slots: u64,
    pub filled: [[u64; WORK_BUCKETS]; 3],
}

impl Census {
    pub fn add(&mut self, o: &Census) {
        self.slots += o.slots;
        for k in 0..3 {
            for b in 0..WORK_BUCKETS {
                self.filled[k][b] += o.filled[k][b];
            }
        }
    }
}

impl std::fmt::Display for Census {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let sum = |a: &[u64; WORK_BUCKETS]| a.iter().sum::<u64>();
        let n: u64 = self.filled.iter().map(sum).sum();
        write!(
            f,
            "{:.1}% of {} slots filled: proofs {} {:?}, disproofs {} {:?}, open {} {:?} (by work 0/1/2-15/16-255/256-4095/4096+)",
            100.0 * n as f64 / self.slots.max(1) as f64,
            self.slots,
            sum(&self.filled[0]),
            self.filled[0],
            sum(&self.filled[1]),
            self.filled[1],
            sum(&self.filled[2]),
            self.filled[2]
        )
    }
}

const NCOUNT: usize = 5 + 6 * WORK_BUCKETS;

/// `POLICY_AGED`: ages count up to this many generations. The generation is one byte of the entry, so ages wrap:
/// an entry neither stored nor read for 256 generations or more (64 table-fulls of stores) looks young again and
/// is kept longer than it should be. That costs only table space, never soundness, and the policy is experimental.
const MAX_AGE: u32 = 40;

/// `POLICY_AGED` settings (see `Table::value`).
#[derive(Clone, Copy, Debug)]
pub struct TableParams {
    /// proofs count as at least this much work
    pub cheap_proof_work: u32,
    /// bonus of searched proofs (work 2 or more) and disproofs, in powers of two of work
    pub proof_bonus: i32,
    pub disproof_bonus: i32,
    /// cost of each generation of age
    pub age_cost: i32,
    /// a new entry is not stored when the least valuable entry of its bucket is worth this much more
    pub keep_margin: i32,
    /// reading an entry two or more generations old restamps it with the current generation
    pub refresh: bool,
    /// bonus of cheap proofs (work 0 or 1: four-threat leaves, replays, nodes decided at once)
    pub cheap_bonus: i32,
}

impl Default for TableParams {
    fn default() -> TableParams {
        TableParams { cheap_proof_work: 16, proof_bonus: 8, disproof_bonus: 4, age_cost: 1, keep_margin: 2, refresh: true, cheap_bonus: 8 }
    }
}

/// Replacement policies (`Table::set_policy`). `POLICY_OLD` (the default): proofs with work 2 or more first, then
/// disproofs, then open entries and cheap proofs (four-threat leaves, replays) by work, so cheap proofs go first; a
/// new entry worth less than half the least valuable one in its bucket is not stored. `POLICY_AGED`
/// (experimental): see `Table::value`; it keeps proofs, replay templates included, over open entries and ages
/// entries by generation. Measured under table pressure it keeps more of the templates but loses the open
/// entries df-pn steers by, and proofs took 15% to 180% more MID calls (solving-strategies.md, "Table pressure").
pub const POLICY_OLD: u8 = 0;
pub const POLICY_AGED: u8 = 1;

/// Lock-free table: buckets of 4 slots of 3 words (key ^ slot_check(d1, d2), d1, d2). A torn write fails the key
/// check. The second data word holds the best move, the width tag, the work and (`POLICY_AGED`) the generation
/// the entry was stored in. With the feature `tt16`, tables of 256 MB or more under `POLICY_OLD` use compact
/// buckets instead: 4 slots of 2 words in one 64-byte cache line (dfpn/slots.rs, `Compact`).
pub struct Table {
    w: Slots,
    buckets: usize,
    /// `Compact` slots (feature `tt16`), else `Wide` ones
    compact: bool,
    /// the bytes `with_bytes` was asked for (`set_policy` lays a compact table out again as a wide one)
    asked: usize,
    policy: u8,
    /// `POLICY_AGED`: the current generation, which advances every `gen_period` sampled stores (about a quarter
    /// of the table's slots in stores)
    generation: AtomicU64,
    ticks: AtomicU64,
    gen_period: u64,
    params: TableParams,
    ctr: Option<Box<[AtomicU64]>>,
    /// the proof epoch `save_proofs_with` records: `PROOF_EPOCH`, or `UNKNOWN_EPOCH` once proofs of another epoch
    /// (or of none) were loaded with `LoadOpts::any_epoch`, so they are not passed on as current ones
    save_epoch: std::sync::atomic::AtomicU32,
    /// the rules of the proofs loaded into the table: `NO_RULES_LOADED`, the one `RULES_*` value of every file
    /// loaded, or `RULES_UNKNOWN` once a file recorded none (formats 1 and 2 never do) or files disagreed.
    /// `save_proofs_with` records the run's rules only when this agrees with them.
    loaded_rules: std::sync::atomic::AtomicU8,
    /// `PROOFS_TRANSFER` / `PROOFS_VCT_ZONES` once a search stored a proof of that mode, or a file with the flag
    /// was loaded: `save_proofs_with` records them
    uncertified: std::sync::atomic::AtomicU8,
    /// the assumption bits (`hygiene::ASSUMED`) of the files and trees loaded into the table: `save_proofs_with`
    /// records them in the mode tag with the run's own mode (`save_mode`)
    taint: std::sync::atomic::AtomicU16,
    /// decided-store epochs (`WN_FILTER`, docs/lab/widenode.md; allocated by the first search that asks for them):
    /// every store of a proof or a disproof bumps the counter of its key's bucket after writing the entry, so a
    /// child whose bucket has not moved since it was read cannot have been decided since
    dec: std::sync::OnceLock<Box<[std::sync::atomic::AtomicU32]>>,
    /// RZS (`ProveOpts::rzs`): the zones of positions proven by transfer, shared by every search on the table
    /// (`Dfpn::tzones` is per search, so a tree worker's walk met another worker's transfers as missing entries)
    pub(crate) tzones: std::sync::Mutex<std::collections::HashMap<u64, zone::ZoneRef>>,
    /// proofs read where they are (`read_in_place`): looked up when the table has no entry
    back: Vec<InPlace>,
}

/// Sorted proofs (`unfold::Hints::Sorted`: the key's high 54 bits, the best move in the low 10) with an index by the
/// key's top bits.
struct InPlace {
    v: std::sync::Arc<Vec<u64>>,
    /// where the keys with each value of the top `IN_PLACE_BITS` bits start
    at: Vec<u32>,
    width: u8,
}

const IN_PLACE_BITS: u32 = 22;

/// `Table::dec`: buckets of decided-store epochs (a power of two; 1 MB of counters)
const DEC_BUCKETS: usize = 1 << 18;

/// `Table::loaded_rules` before any proofs file was loaded
const NO_RULES_LOADED: u8 = 0xff;

/// One search's view of a shared `Table`: it takes canonical position keys and adds the attacker's salt, so
/// searches for different attackers in one table never read each other's entries.
#[derive(Clone, Copy)]
pub struct TableView<'a> {
    pub table: &'a Table,
    salt: u64,
}

impl<'a> TableView<'a> {
    pub fn new(table: &'a Table, attacker: u8) -> TableView<'a> {
        TableView { table, salt: attacker_salt(attacker) }
    }
    /// the entry of the position whose `canon_key()` is `canon`
    #[inline]
    pub fn get(&self, canon: u64) -> Option<Entry> {
        self.table.get(canon ^ self.salt)
    }
    #[inline]
    pub fn put(&self, canon: u64, e: Entry) {
        self.table.put(canon ^ self.salt, e)
    }
    /// the decided-store epoch of the bucket of the position whose `canon_key()` is `canon` (`Table::dec`; 0 when
    /// the table keeps none)
    #[inline]
    pub fn epoch(&self, canon: u64) -> u32 {
        self.table.decided_epoch(canon ^ self.salt)
    }
    /// `Table::put_soft`
    #[inline]
    pub fn put_soft(&self, canon: u64, e: Entry) {
        self.table.put_soft(canon ^ self.salt, e)
    }
}

impl Table {
    /// the size `with_bytes(bytes)` allocates: the largest power of two number of 96-byte buckets that fits in
    /// `bytes` (`with_bytes(actual_bytes(b))` allocates `actual_bytes(b)`; the old rounding halved a size that was
    /// already a power of two buckets, so the benches' per-position tables were half the size they printed).
    /// Feature `tt16`: of 64-byte buckets when that makes 2^22 buckets or more (256 MB).
    pub fn actual_bytes(bytes: usize) -> usize {
        match Table::compact_count(bytes) {
            Some(n) => n * 64,
            None => Table::bucket_count(bytes) * 96,
        }
    }
    fn pow2_below(n: usize) -> usize {
        1 << (usize::BITS - 1 - n.max(1).leading_zeros())
    }
    /// wide buckets in `bytes`
    fn bucket_count(bytes: usize) -> usize {
        Table::pow2_below(bytes / 96)
    }
    /// compact buckets in `bytes`, if the table is compact
    fn compact_count(bytes: usize) -> Option<usize> {
        let n = Table::pow2_below(bytes / 64);
        (cfg!(feature = "tt16") && n >= slots::COMPACT_MIN_BUCKETS).then_some(n)
    }
    pub fn with_bytes(bytes: usize) -> Table {
        let (buckets, compact) = match Table::compact_count(bytes) {
            Some(n) => (n, true),
            None => (Table::bucket_count(bytes), false),
        };
        let w = Slots::zeroed(buckets * if compact { 8 } else { 12 });
        // stores are sampled 1 in 64 for the generation clock
        let gen_period = ((buckets as u64 * 4) / 4 / 64).max(1);
        Table { w, buckets, compact, asked: bytes, policy: POLICY_OLD, generation: AtomicU64::new(0), ticks: AtomicU64::new(0), gen_period, params: TableParams::default(), ctr: None, save_epoch: std::sync::atomic::AtomicU32::new(PROOF_EPOCH), loaded_rules: std::sync::atomic::AtomicU8::new(NO_RULES_LOADED), uncertified: std::sync::atomic::AtomicU8::new(0), taint: std::sync::atomic::AtomicU16::new(0), dec: std::sync::OnceLock::new(), tzones: std::sync::Mutex::new(std::collections::HashMap::new()), back: Vec::new() }
    }
    /// the slot layout's name, and whether the table is on large pages (`--large-pages`)
    pub fn layout(&self) -> (&'static str, bool) {
        (if self.compact { "compact 16-byte entries, 64-byte buckets" } else { "24-byte entries, 96-byte buckets" }, self.w.large())
    }
    /// Starts keeping decided-store epochs (`Table::dec`): from now on every store of a proof or a disproof bumps
    /// its key's bucket. Idempotent.
    pub fn enable_decided_epochs(&self) {
        self.dec.get_or_init(|| (0..DEC_BUCKETS).map(|_| std::sync::atomic::AtomicU32::new(0)).collect());
    }
    /// The decided-store epoch of `key`'s bucket (0 when the table keeps none). Read before the entry: a store
    /// after this read bumps the epoch after it is written.
    #[inline]
    pub fn decided_epoch(&self, key: u64) -> u32 {
        self.dec.get().map_or(0, |d| d[key as usize & (DEC_BUCKETS - 1)].load(std::sync::atomic::Ordering::Acquire))
    }
    pub fn bytes(&self) -> usize {
        self.w.len() * 8
    }
    /// The proof epoch this table's proofs files record (`PROOF_EPOCH` unless proofs of another epoch were
    /// loaded into it).
    pub fn save_epoch(&self) -> u32 {
        self.save_epoch.load(Relaxed)
    }
    /// Marks the table as holding proofs of uncertified modes (`PROOFS_TRANSFER`, `PROOFS_VCT_ZONES`). Called
    /// before such a proof (or a list it rests on) is stored, so a save that reads the proof also reads the mark
    /// (the release fence here pairs with the acquire fence in `save_proofs_with`). A search calls it for every
    /// such proof, so the shared word is only written the first time.
    pub fn mark_uncertified(&self, flags: u8) {
        let f = flags & PROOFS_UNCERTIFIED;
        if self.uncertified.load(Relaxed) & f != f {
            self.uncertified.fetch_or(f, Relaxed);
        }
        std::sync::atomic::fence(std::sync::atomic::Ordering::Release);
    }
    /// The uncertified-mode flags this table's proofs files record (0: none).
    pub fn uncertified(&self) -> u8 {
        self.uncertified.load(Relaxed)
    }
    /// Notes that an input with these assumption bits (`hygiene::Admit::bits`) was loaded into the table: a
    /// proofs file, or a resumed tree's proofs. Called before its records reach the table (the release fence pairs
    /// with the acquire fence in `save_proofs_with`, as `mark_uncertified`). `LATTICE_KEYS` is dropped: the key
    /// family of this table's files is the run's own (`save_mode`), never an input's.
    pub fn note_loaded_mode(&self, bits: u16) {
        let b = bits & crate::hygiene::ASSUMED & !crate::hygiene::LATTICE_KEYS;
        if b != 0 && self.taint.load(Relaxed) & b != b {
            self.taint.fetch_or(b, Relaxed);
        }
        std::sync::atomic::fence(std::sync::atomic::Ordering::Release);
    }
    /// The assumption bits of everything loaded into the table (0: only strict or whitelisted inputs, or none).
    pub fn taint(&self) -> u16 {
        self.taint.load(Relaxed)
    }
    /// The mode tag this table's proofs files record: `TAGGED`, the run's infinite-board mode, and the taint.
    pub fn save_mode(&self) -> u16 {
        crate::hygiene::TAGGED | crate::hygiene::run_mode() | self.taint()
    }
    /// The rules byte (`RULES_*`) this table's proofs files record for a run under `tournament`: the run's rules,
    /// or `RULES_UNKNOWN` once proofs of unrecorded or other rules were loaded into it.
    pub fn save_rules(&self, tournament: Option<bool>) -> u8 {
        let run = rules_byte(tournament);
        match self.loaded_rules.load(Relaxed) {
            NO_RULES_LOADED => run,
            r if r == run => run,
            _ => RULES_UNKNOWN,
        }
    }
    /// Notes that proofs made under the rules `r` (`RULES_*`) were loaded.
    fn note_loaded_rules(&self, r: u8) {
        let mut x = self.loaded_rules.load(Relaxed);
        loop {
            let n = if x == NO_RULES_LOADED || x == r { r } else { RULES_UNKNOWN };
            match self.loaded_rules.compare_exchange_weak(x, n, Relaxed, Relaxed) {
                Ok(_) => return,
                Err(y) => x = y,
            }
        }
    }
    /// Sets the replacement policy; before the first store. Compact slots keep no generation, so a compact table
    /// set to another policy than `POLICY_OLD` is laid out again with wide buckets (in at most the bytes it was
    /// asked for).
    pub fn set_policy(&mut self, p: u8) {
        self.policy = p;
        if p != POLICY_OLD && self.compact {
            self.buckets = Table::bucket_count(self.asked);
            self.compact = false;
            self.w = Slots::zeroed(self.buckets * 12);
            self.gen_period = ((self.buckets as u64 * 4) / 4 / 64).max(1);
        }
    }
    pub fn policy(&self) -> u8 {
        self.policy
    }
    pub fn set_params(&mut self, p: TableParams) {
        self.params = p;
    }
    pub fn params(&self) -> TableParams {
        self.params
    }
    /// Counts what every `put` does (`counts`). Atomic counters on one cache line: costly when many threads share
    /// the table.
    pub fn enable_counters(&mut self) {
        self.ctr = Some((0..NCOUNT).map(|_| AtomicU64::new(0)).collect());
    }
    pub fn counts(&self) -> Option<TableCounts> {
        let c = self.ctr.as_ref()?;
        let g = |i: usize| c[i].load(Relaxed);
        let mut t = TableCounts { puts: g(0), empty: g(1), same: g(2), proof_rewrites: g(3), proof_kept: g(4), ..Default::default() };
        for k in 0..3 {
            for b in 0..WORK_BUCKETS {
                t.evicted[k][b] = g(5 + k * WORK_BUCKETS + b);
                t.dropped[k][b] = g(5 + (3 + k) * WORK_BUCKETS + b);
            }
        }
        Some(t)
    }
    #[inline]
    fn count(&self, i: usize) {
        if let Some(c) = &self.ctr {
            c[i].fetch_add(1, Relaxed);
        }
    }
    /// the current generation (`POLICY_AGED`)
    pub fn generation(&self) -> u64 {
        self.generation.load(Relaxed)
    }
    /// The first word of `key`'s bucket in a table of layout `L`.
    #[inline]
    fn base<L: Layout>(&self, key: u64) -> usize {
        ((key >> 20) as usize & (self.buckets - 1)) * L::BUCKET
    }
    pub fn get(&self, key: u64) -> Option<Entry> {
        #[cfg(feature = "tt16")]
        if self.compact {
            return self.get_in::<Compact>(key);
        }
        let e = self.get_in::<Wide>(key);
        if self.back.is_empty() || e.is_some_and(|e| e.pn == 0) { e } else { self.get_back(key).or(e) }
    }
    /// Answers `get` from these sorted proofs too, without copying them. `all`: they hold every proof of their
    /// search, so they can serve as templates. Only for tables whose results are checked by other means (`certify`):
    /// the last 10 bits of the key are not compared.
    pub fn read_in_place(&mut self, v: std::sync::Arc<Vec<u64>>, all: bool) {
        let mut at = vec![0u32; (1 << IN_PLACE_BITS) + 1];
        for &x in v.iter() {
            at[(x >> (64 - IN_PLACE_BITS)) as usize + 1] += 1;
        }
        for i in 1..at.len() {
            at[i] += at[i - 1];
        }
        self.back.push(InPlace { v, at, width: if all { ANYW } else { LOADED } });
    }
    fn get_back(&self, key: u64) -> Option<Entry> {
        let k = key & !1023;
        for b in &self.back {
            let t = (key >> (64 - IN_PLACE_BITS)) as usize;
            let part = &b.v[b.at[t] as usize..b.at[t + 1] as usize];
            let i = part.partition_point(|&x| x < k);
            if let Some(&x) = part.get(i).filter(|&&x| x & !1023 == k) {
                let m = (x & 1023) as u16;
                // a proof without a move is only of use to a walk that can rebuild it (`all`); elsewhere it would
                // answer "proven" with nothing to play (certify's RepairProvedNoMove holes)
                if m == 1023 && b.width != ANYW {
                    continue;
                }
                return Some(Entry { pn: 0, dn: INF, best: if m == 1023 { NOMOVE } else { m }, width: b.width, work: 2 });
            }
        }
        None
    }
    #[inline]
    fn get_in<L: Layout>(&self, key: u64) -> Option<Entry> {
        let b = self.base::<L>(key);
        for s in 0..4 {
            let i = b + L::SLOT * s;
            let r = L::load(&self.w, i);
            if !L::empty(r) && L::is(r, key) {
                if self.params.refresh && self.policy != POLICY_OLD {
                    let g = self.generation.load(Relaxed) as u8;
                    if g.wrapping_sub(L::stamp(r)) >= 2 {
                        L::restamp(&self.w, i, key, r, g);
                    }
                }
                return Some(L::entry(r));
            }
        }
        None
    }
    pub fn put(&self, key: u64, e: Entry) {
        #[cfg(feature = "tt16")]
        if self.compact {
            return self.put_old::<Compact>(key, e, false);
        }
        if self.policy == POLICY_OLD { self.put_old::<Wide>(key, e, false) } else { self.put_aged::<Wide>(key, e) }
    }

    /// As `put` (`POLICY_OLD`), but another position's proof is never evicted: the entry goes to an empty slot, over
    /// its own position's entry, or over the least valuable entry of its bucket that is not a proof, else it is
    /// dropped. For the cheap proofs a replay stores along the way (`ProveOpts::replay_soft`): a replay's template
    /// is made of cheap proofs too, and one template entry lost fails every later replay through it. Under
    /// `POLICY_AGED`, `put`.
    pub fn put_soft(&self, key: u64, e: Entry) {
        #[cfg(feature = "tt16")]
        if self.compact {
            return self.put_old::<Compact>(key, e, true);
        }
        if self.policy == POLICY_OLD { self.put_old::<Wide>(key, e, true) } else { self.put_aged::<Wide>(key, e) }
    }

    #[inline]
    fn write<L: Layout>(&self, i: usize, key: u64, e: &Entry, g: u8) {
        L::store(&self.w, i, key, e, g);
        // a proof (pn 0) or a disproof (dn 0): bump its bucket's decided-store epoch (`WN_FILTER`)
        if let Some(d) = self.dec.get() {
            if e.pn == 0 || e.dn == 0 {
                d[key as usize & (DEC_BUCKETS - 1)].fetch_add(1, std::sync::atomic::Ordering::Release);
            }
        }
    }

    fn put_old<L: Layout>(&self, key: u64, e: Entry, spare_proofs: bool) {
        self.count(0);
        let b = self.base::<L>(key);
        // the entry as the slot will hold it, so that it is weighed as the entries already there are
        let e = L::norm(e);
        let prio = |x: &Entry| -> u64 {
            // searched proofs are kept longest, then decided entries, then open ones by effort; cheap proofs (four
            // threats, replays: work 0 or 1) are quick to find again and rank lowest
            (if x.pn == 0 && x.work >= 2 { 3u64 << 32 } else if x.pn == 0 { 0 } else if x.dn == 0 { 1u64 << 32 } else { 0 }) + x.work as u64
        };
        let mut victim = 0;
        let mut vp = u64::MAX;
        let mut ve = None;
        for s in 0..4 {
            let i = b + L::SLOT * s;
            let r = L::load(&self.w, i);
            if L::empty(r) {
                victim = s;
                vp = 0;
                ve = None;
                self.count(1);
                break;
            }
            if L::is(r, key) {
                let old = L::entry(r);
                // never replace a proof by anything else
                if old.pn == 0 && e.pn != 0 {
                    self.count(4);
                    return;
                }
                self.count(2);
                if old.pn == 0 {
                    self.count(3);
                }
                victim = s;
                vp = 0;
                ve = None;
                break;
            }
            let o = L::entry(r);
            if spare_proofs && o.pn == 0 {
                continue;
            }
            let p = prio(&o);
            if p < vp {
                vp = p;
                victim = s;
                ve = Some(o);
            }
        }
        if vp == u64::MAX {
            // `put_soft`: four proofs of other positions
            self.count(5 + (3 + kind_of(&e)) * WORK_BUCKETS + work_bucket(e.work));
            return;
        }
        if vp != 0 && prio(&e) < vp / 2 {
            // keep a much more valuable entry
            self.count(5 + (3 + kind_of(&e)) * WORK_BUCKETS + work_bucket(e.work));
            return;
        }
        if let Some(o) = ve {
            self.count(5 + kind_of(&o) * WORK_BUCKETS + work_bucket(o.work));
        }
        self.write::<L>(b + L::SLOT * victim, key, &e, 0);
    }

    /// `POLICY_AGED`: how much an entry is worth keeping, in powers of two of work. Proofs count at least
    /// `cheap_proof_work` (four-threat leaves and replays are stored with work 0 or 1, but a replay through a
    /// template needs every node of the template's tree), and get `proof_bonus` (they hold for every width and
    /// never change), disproofs `disproof_bonus`; each generation of age costs `age_cost`.
    #[inline]
    fn value(&self, e: &Entry, age: u32) -> i32 {
        let p = &self.params;
        let w = if e.pn == 0 { e.work.max(p.cheap_proof_work) } else { e.work };
        let lw = 32 - w.leading_zeros() as i32;
        let kind = if e.pn == 0 {
            if e.work >= 2 { p.proof_bonus } else { p.cheap_bonus }
        } else if e.dn == 0 {
            p.disproof_bonus
        } else {
            0
        };
        kind + lw - p.age_cost * age.min(MAX_AGE) as i32
    }

    /// The generation for a store of `key`: one store in 64 (by key) ticks the clock.
    #[inline]
    fn tick(&self, key: u64) -> u64 {
        if key & 63 == 0 {
            let t = self.ticks.fetch_add(1, Relaxed) + 1;
            if t % self.gen_period == 0 {
                return self.generation.fetch_add(1, Relaxed) + 1;
            }
        }
        self.generation.load(Relaxed)
    }

    /// `POLICY_AGED` stores (wide slots only: compact ones keep no generation, `set_policy`)
    fn put_aged<L: Layout>(&self, key: u64, mut e: Entry) {
        self.count(0);
        let g = self.tick(key) as u8;
        let b = self.base::<L>(key);
        let mut empty = usize::MAX;
        let (mut victim, mut vv, mut ve) = (0, i32::MAX, Entry::default());
        for s in 0..4 {
            let i = b + L::SLOT * s;
            let r = L::load(&self.w, i);
            if L::empty(r) {
                if empty == usize::MAX {
                    empty = s;
                }
                continue;
            }
            let o = L::entry(r);
            if L::is(r, key) {
                // never replace a proof by anything else; a proof rewritten keeps the larger work
                if o.pn == 0 && e.pn != 0 {
                    self.count(4);
                    return;
                }
                self.count(2);
                if o.pn == 0 {
                    self.count(3);
                    e.work = e.work.max(o.work);
                }
                self.write::<L>(i, key, &e, g);
                return;
            }
            let v = self.value(&o, g.wrapping_sub(L::stamp(r)) as u32);
            if v < vv {
                (victim, vv, ve) = (s, v, o);
            }
        }
        if empty != usize::MAX {
            self.count(1);
            self.write::<L>(b + L::SLOT * empty, key, &e, g);
            return;
        }
        if self.value(&e, 0) + self.params.keep_margin < vv {
            // the least valuable entry here is worth much more than the new one
            self.count(5 + (3 + kind_of(&e)) * WORK_BUCKETS + work_bucket(e.work));
            return;
        }
        self.count(5 + kind_of(&ve) * WORK_BUCKETS + work_bucket(ve.work));
        self.write::<L>(b + L::SLOT * victim, key, &e, g);
    }
    /// (proofs, disproofs, open) among the filled slots of the first `sample` buckets
    pub fn census(&self, sample: usize) -> (usize, usize, usize) {
        let c = self.census_detail(sample);
        let sum = |k: usize| c.filled[k].iter().sum::<u64>() as usize;
        (sum(0), sum(1), sum(2))
    }
    /// The filled slots of the first `sample` buckets by kind and work bucket.
    pub fn census_detail(&self, sample: usize) -> Census {
        #[cfg(feature = "tt16")]
        if self.compact {
            return self.census_in::<Compact>(sample);
        }
        self.census_in::<Wide>(sample)
    }
    fn census_in<L: Layout>(&self, sample: usize) -> Census {
        let mut c = Census::default();
        let n = sample.min(self.buckets);
        c.slots = n as u64 * 4;
        for b in 0..n {
            for s in 0..4 {
                let r = L::load(&self.w, b * L::BUCKET + L::SLOT * s);
                if L::empty(r) {
                    continue;
                }
                let e = L::entry(r);
                c.filled[kind_of(&e)][work_bucket(e.work)] += 1;
            }
        }
        c
    }
    /// Calls `f(key, entry)` for every proof in the table (torn slots skipped).
    fn each_proof(&self, f: impl FnMut(u64, Entry)) {
        #[cfg(feature = "tt16")]
        if self.compact {
            return self.each_proof_in::<Compact>(f);
        }
        self.each_proof_in::<Wide>(f)
    }
    fn each_proof_in<L: Layout>(&self, mut f: impl FnMut(u64, Entry)) {
        for b in 0..self.buckets {
            for s in 0..4 {
                let r = L::load(&self.w, b * L::BUCKET + L::SLOT * s);
                if L::empty(r) {
                    continue;
                }
                let e = L::entry(r);
                if e.pn != 0 {
                    continue;
                }
                let key = L::key(r, b);
                // a slot torn by a concurrent write reads back as a pseudo-random key, which belongs to another
                // bucket
                if self.base::<L>(key) == b * L::BUCKET {
                    f(key, e);
                }
            }
        }
    }
    /// Writes the table's proofs with work at least `min_work` to `path` (format 3, no rules recorded): proofs
    /// survive a restart (`load_proofs`). With `min_work` 0 every proof is saved, the cheap ones too (four-threat
    /// leaves, replays, nodes decided at once), so the file is complete and its proofs reload replayable. Returns
    /// the number of proofs saved.
    pub fn save_proofs(&self, path: &str, min_work: u32) -> std::io::Result<usize> {
        self.save_proofs_with(path, SaveOpts { min_work, ..SaveOpts::default() }).map(|r| r.saved)
    }
    /// Writes the table's proofs to `path` (format 3) through a temporary file renamed into place. With
    /// `o.min_work` above 0, or more than `o.max` proofs, some are left out (the proofs of least work: whole powers
    /// of two of work, then the rest of the last one in table order), and the file is marked partial: its proofs
    /// reload tagged `LOADED`, since their trees have holes. A complete file holds every proof the table held. (A
    /// proof whose tree the table had already lost to replacement replays no better after a reload than before.)
    /// Proofs made by proof transfer (`TRANSFERRED`: no tree of their own) are saved as `LOADED` ones, in complete
    /// files too: they reload as proven but never as replay templates or zone-walk nodes. The header records the
    /// table's uncertified-mode flags (`mark_uncertified`); if a search adds one while the file is written (its
    /// proof may be in the file), the file is written again.
    pub fn save_proofs_with(&self, path: &str, o: SaveOpts) -> std::io::Result<ProofsSaved> {
        use std::io::Write;
        let (min_work, max) = (o.min_work, o.max);
        // proofs by bit length of their work, to find the cut-off when the cap bites
        let mut hist = [0usize; 33];
        self.each_proof(|_, e| {
            if e.work >= min_work {
                hist[(32 - e.work.leading_zeros()) as usize] += 1;
            }
        });
        let eligible: usize = hist.iter().sum();
        let (mut cut, mut above) = (0usize, 0usize);
        if eligible > max {
            // the smallest bit length whose proofs, with all the larger ones, still fit
            cut = 33;
            while cut > 0 && above + hist[cut - 1] <= max {
                cut -= 1;
                above += hist[cut];
            }
        }
        // bit length cut - 1 fills the rest of the cap
        let mut room = max.saturating_sub(above);
        // nothing left out (with cut 0 every proof passes, also ones other threads store meanwhile)
        let complete = min_work == 0 && cut == 0;
        let unc = self.uncertified();
        let mode = self.save_mode();
        let mut head = [0u8; HEAD3];
        head[..4].copy_from_slice(&self.save_epoch().to_le_bytes());
        head[4] = (if complete { PROOFS_COMPLETE } else { 0 }) | unc;
        head[5] = self.save_rules(o.tournament);
        head[6..8].copy_from_slice(&mode.to_le_bytes());
        let tmp = format!("{path}.tmp");
        let mut out = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp)?);
        out.write_all(PROOFS_MAGIC3)?;
        out.write_all(&head)?;
        let (mut n, mut h, mut err) = (0usize, head_hash(&head), None);
        self.each_proof(|key, e| {
            if err.is_some() || e.work < min_work {
                return;
            }
            let bl = (32 - e.work.leading_zeros()) as usize;
            if bl < cut {
                if bl + 1 != cut || room == 0 {
                    return;
                }
                room -= 1;
            }
            let mut r = [0u8; REC3];
            r[..8].copy_from_slice(&key.to_le_bytes());
            r[8..10].copy_from_slice(&e.best.to_le_bytes());
            r[10..14].copy_from_slice(&e.work.to_le_bytes());
            // a proof made by transfer has no tree of its own in the table (the template's tree proves it):
            // saved as a treeless `LOADED` proof, so that a complete file never offers it as a replay template
            // (and `read_records3` only takes `ANYW` and `LOADED` records)
            r[14] = if e.width == TRANSFERRED { LOADED } else { e.width };
            h = record_hash(h, &r);
            n += 1;
            if let Err(x) = out.write_all(&r) {
                err = Some(x);
            }
        });
        if let Some(x) = err {
            return Err(x);
        }
        out.write_all(&(n as u64).to_le_bytes())?;
        out.write_all(&h.to_le_bytes())?;
        out.into_inner().map_err(|e| e.into_error())?.sync_all()?;
        std::sync::atomic::fence(std::sync::atomic::Ordering::Acquire);
        if self.uncertified() != unc || self.save_mode() != mode {
            // a proof of an uncertified mode was stored, or a tainted input loaded, while the file was written: write
            // it again with the flag (flags and taint bits are only ever added, so this repeats a bounded number of
            // times)
            return self.save_proofs_with(path, o);
        }
        std::fs::rename(&tmp, path)?;
        Ok(ProofsSaved { saved: n, eligible, complete, uncertified: unc, bytes: (8 + HEAD3 + n * REC3 + 16) as u64, mode })
    }
    /// Reloads a proofs file of this prover's proof epoch (`load_proofs_with`, default settings). Returns the
    /// number of records stored.
    pub fn load_proofs(&self, path: &str) -> std::io::Result<usize> {
        self.load_proofs_with(path, LoadOpts::default()).map(|r| r.stored)
    }
    /// Reloads a file written by `save_proofs_with`: format 3 of this proof epoch (of another epoch, or format 2,
    /// only with `o.any_epoch`; format 2 proofs load tagged `LOADED`). A format 3 file is checked whole (size,
    /// record count, checksum, header, proof tags, best moves) before any record goes into the table, and its
    /// proofs load as they were saved if the file is complete, tagged `LOADED` if it is partial. A file in the old
    /// headerless format (unsalted keys: no record of which side attacked) is refused with
    /// `ErrorKind::InvalidData`; `load_proofs_legacy` reads it when the caller knows the attacker. A position the
    /// table holds as proven already keeps its entry, except that a `LOADED` or `TRANSFERRED` one gives way to a
    /// replayable record. A file marked as holding proofs of uncertified modes is refused unless `o.uncertified`.
    /// Every load goes through the hygiene gate (`hygiene::check_input`, unless `o.hints_only`): a run without
    /// infinite-board options refuses a file tagged non-strict, and an untagged one not on the strict whitelist;
    /// the file's assumption bits taint the table's mode tag (`note_loaded_mode`).
    pub fn load_proofs_with(&self, path: &str, o: LoadOpts) -> std::io::Result<ProofsLoaded> {
        use std::io::{Read, Seek, SeekFrom};
        let invalid = |what: String| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{path} {what}"));
        // one handle for both passes
        let file = open_for_load(path)?;
        let len = file.metadata()?.len();
        let mut f = std::io::BufReader::with_capacity(1 << 20, file);
        let mut magic = [0u8; 8];
        if len >= 8 {
            f.read_exact(&mut magic)?;
        }
        if len >= 8 && &magic == PROOFS_MAGIC3 {
            let fixed = (8 + HEAD3 + 16) as u64;
            if len < fixed || (len - fixed) % REC3 as u64 != 0 {
                return Err(invalid(
                    "is a truncated format 3 proofs file, or one from the first format 3 binary (ba8cf64, no header), which this prover does not read: not loaded".into(),
                ));
            }
            let n = ((len - fixed) / REC3 as u64) as usize;
            let mut head = [0u8; HEAD3];
            f.read_exact(&mut head)?;
            let tag = u16::from_le_bytes([head[6], head[7]]);
            let tag_opt = (tag != 0).then_some(tag);
            // first pass: every record and the trailer, before anything goes into the table; an untagged file that
            // a denying gate will look up in the strict whitelist is hashed on the way (every byte of the file)
            let mut sha = (!o.hints_only && crate::hygiene::needs_hash(tag_opt)).then(|| {
                let mut s = crate::sha256::Sha256::new();
                s.update(&magic);
                s.update(&head);
                s
            });
            let mut t = [0u8; 16];
            let h = match sha.as_mut() {
                Some(s) => {
                    let mut tee = crate::sha256::Tee { inner: &mut f, hash: s };
                    let h = read_records3(&mut tee, &head, n, path, |_, _| {})?;
                    tee.read_exact(&mut t)?;
                    h
                }
                None => {
                    let h = read_records3(&mut f, &head, n, path, |_, _| {})?;
                    f.read_exact(&mut t)?;
                    h
                }
            };
            let digest = sha.map(|s| s.finish());
            let count = u64::from_le_bytes(t[..8].try_into().unwrap());
            if count != n as u64 || u64::from_le_bytes(t[8..].try_into().unwrap()) != h {
                return Err(invalid(format!("fails its checksum (records {n}, trailer says {count}): not loaded")));
            }
            // the checksum covers the header, so from here on a header is as it was written
            let epoch = u32::from_le_bytes(head[..4].try_into().unwrap());
            let (flags, rules) = (head[4], head[5]);
            if flags & !(PROOFS_COMPLETE | PROOFS_UNCERTIFIED) != 0 || rules > RULES_TOURNAMENT || !crate::hygiene::tag_known(tag) {
                return Err(invalid("has a header this prover does not know: not loaded".into()));
            }
            let unc = flags & PROOFS_UNCERTIFIED;
            if unc != 0 && !o.uncertified {
                return Err(invalid(format!(
                    "holds proofs of modes whose soundness is not certified ({}): not loaded (--load-proofs-uncertified loads it, and this run's proofs files are then marked the same)",
                    uncertified_names(unc)
                )));
            }
            // the epoch the proofs are taken as
            let eff = o.assume_epoch.unwrap_or(epoch);
            if eff != PROOF_EPOCH && !o.any_epoch {
                return Err(invalid(format!(
                    "was saved by proof epoch {epoch}, and this prover is epoch {PROOF_EPOCH}: its proofs may predate a soundness fix. Not loaded (--load-proofs-any-epoch loads it anyway; --proofs-assume-epoch {PROOF_EPOCH} when the file is known to be of this epoch)"
                )));
            }
            if let Some(t) = o.tournament {
                if rules != RULES_UNKNOWN && rules != rules_byte(Some(t)) {
                    return Err(invalid(format!(
                        "holds proofs made under the {} rule, and this run uses the {} rule: not loaded",
                        rules_name(rules),
                        rules_name(rules_byte(Some(t)))
                    )));
                }
            }
            // the hygiene gate (mode tag, strict whitelist)
            let admit = if o.hints_only {
                crate::hygiene::taint_of(tag_opt)
            } else {
                crate::hygiene::check_input(crate::hygiene::gate(), crate::hygiene::run_mode(), "proofs file", true, tag_opt, &mut || match digest {
                    Some(d) => Ok(d),
                    None => {
                        f.seek(SeekFrom::Start(0))?;
                        crate::sha256::of_reader((&mut f).take(len))
                    }
                })
                .map_err(invalid)?
            };
            // from here on records may reach the table (the second pass can still fail part way), so the table
            // stops saving as current first
            if eff != PROOF_EPOCH {
                self.save_epoch.store(UNKNOWN_EPOCH, Relaxed);
            }
            self.mark_uncertified(unc);
            self.note_loaded_rules(rules);
            self.note_loaded_mode(admit.bits);
            let complete = flags & PROOFS_COMPLETE != 0;
            let mut r = ProofsLoaded { format: 3, epoch: Some(epoch), assumed_epoch: o.assume_epoch, rules, complete, uncertified: unc, records: n, mode: tag_opt, admit, ..Default::default() };
            // second pass, storing (it checks every record and the checksum again)
            f.seek(SeekFrom::Start((8 + HEAD3) as u64))?;
            let h2 = read_records3(&mut f, &head, n, path, |key, e| self.load_one(key, if complete { e } else { Entry { width: LOADED, ..e } }, &mut r))?;
            if h2 != h {
                return Err(invalid(format!("changed while it was loaded ({} of its records were stored)", r.stored)));
            }
            return Ok(r);
        }
        f.seek(SeekFrom::Start(0))?;
        let mut b = Vec::new();
        f.read_to_end(&mut b)?;
        if b.len() >= 8 && &b[..8] == PROOFS_MAGIC && (b.len() - 8) % 10 == 0 {
            let current = o.assume_epoch == Some(PROOF_EPOCH);
            if !o.any_epoch && !current {
                return Err(invalid(format!(
                    "is a format 2 proofs file, which records no proof epoch: its proofs may predate a soundness fix (format 2 files were written both before and after the capture-flank zone fix, and all before proof epoch 2). Not loaded (--load-proofs-any-epoch loads it anyway; --proofs-assume-epoch {PROOF_EPOCH} takes it as this epoch's, only for a file whose proofs are known to be still valid)"
                )));
            }
            let admit = if o.hints_only {
                crate::hygiene::taint_of(None)
            } else {
                crate::hygiene::check_input(crate::hygiene::gate(), crate::hygiene::run_mode(), "proofs file", true, None, &mut || Ok(crate::sha256::digest(&b))).map_err(invalid)?
            };
            let mut r = ProofsLoaded { format: 2, assumed_epoch: o.assume_epoch, records: (b.len() - 8) / 10, admit, ..Default::default() };
            // every record is checked before any is stored, so a refused file leaves the table as it was
            self.note_loaded_mode(admit.bits);
            self.load_records(&b[8..], 0, &mut r).map_err(invalid)?;
            if !current {
                self.save_epoch.store(UNKNOWN_EPOCH, Relaxed);
            }
            self.note_loaded_rules(RULES_UNKNOWN);
            return Ok(r);
        }
        let what = if b.len() % 10 == 0 { "is an old-format proofs file (no header, keys without the attacker salt)" } else { "is not a proofs file" };
        Err(invalid(what.into()))
    }
    /// Puts a loaded proof into the table, unless the position is proven here already (a `LOADED` or `TRANSFERRED`
    /// proof, which has no tree in the table, gives way to a replayable one), and counts what happened.
    fn load_one(&self, key: u64, e: Entry, r: &mut ProofsLoaded) {
        if self.get(key).is_some_and(|x| x.pn == 0 && ((x.width != LOADED && x.width != TRANSFERRED) || e.width == LOADED)) {
            r.known += 1;
            return;
        }
        self.put(key, e);
        if self.get(key).is_some_and(|x| x.pn == 0 && x.width == e.width) {
            r.stored += 1;
        } else {
            r.dropped += 1;
        }
    }
    /// Reloads an old-format (headerless) proofs file whose proofs were all searched with `attacker` attacking.
    /// Such files predate the proof epochs: load one only when its proofs are known to be still valid. Returns the
    /// number of records stored.
    pub fn load_proofs_legacy(&self, path: &str, attacker: u8) -> std::io::Result<usize> {
        let b = std::fs::read(path)?;
        let invalid = |what: String| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{path} {what}"));
        if (b.len() >= 8 && (&b[..8] == PROOFS_MAGIC || &b[..8] == PROOFS_MAGIC3)) || b.len() % 10 != 0 {
            return Err(invalid("is not an old-format proofs file".into()));
        }
        let admit = crate::hygiene::check_input(crate::hygiene::gate(), crate::hygiene::run_mode(), "proofs file", true, None, &mut || Ok(crate::sha256::digest(&b))).map_err(invalid)?;
        let mut r = ProofsLoaded { format: 1, records: b.len() / 10, admit, ..Default::default() };
        self.note_loaded_mode(admit.bits);
        self.load_records(&b, attacker_salt(attacker), &mut r).map_err(invalid)?;
        self.save_epoch.store(UNKNOWN_EPOCH, Relaxed);
        self.note_loaded_rules(RULES_UNKNOWN);
        Ok(r.stored)
    }
    /// Format 1 and 2 records (key, best move): searched proofs only, so they load tagged `LOADED` (not
    /// replayable). Every record is checked before any is stored.
    fn load_records(&self, b: &[u8], salt: u64, r: &mut ProofsLoaded) -> Result<(), String> {
        let best_of = |c: &[u8]| u16::from_le_bytes(c[8..10].try_into().unwrap());
        if let Some(c) = b.chunks_exact(10).find(|c| !valid_best(best_of(c))) {
            return Err(format!("has a record whose best move is off the board ({}): not loaded", best_of(c)));
        }
        for c in b.chunks_exact(10) {
            let key = u64::from_le_bytes(c[..8].try_into().unwrap()) ^ salt;
            self.load_one(key, Entry { pn: 0, dn: INF, best: best_of(c), width: LOADED, work: 1 << 20 }, r);
        }
        Ok(())
    }
}

const PROOFS_SEED: u64 = 0x9e37_79b9_7f4a_7c15;

/// the format 3 checksum's start: the seed mixed with the header
fn head_hash(head: &[u8; HEAD3]) -> u64 {
    fmix64(PROOFS_SEED ^ u64::from_le_bytes(*head))
}

/// Reads `n` format 3 records, refusing any that is not a proof or whose best move is off the board, and returns
/// the checksum of `head` and the records; `each` gets every record as an entry.
fn read_records3(f: &mut impl std::io::Read, head: &[u8; HEAD3], n: usize, path: &str, mut each: impl FnMut(u64, Entry)) -> std::io::Result<u64> {
    let mut h = head_hash(head);
    let mut r = [0u8; REC3];
    for _ in 0..n {
        f.read_exact(&mut r)?;
        let key = u64::from_le_bytes(r[..8].try_into().unwrap());
        let best = u16::from_le_bytes(r[8..10].try_into().unwrap());
        let work = u32::from_le_bytes(r[10..14].try_into().unwrap());
        let width = r[14];
        if (width != ANYW && width != LOADED) || !valid_best(best) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("{path} has a record that is not a proof (tag {width}, best move {best}): not loaded"),
            ));
        }
        h = record_hash(h, &r);
        each(key, Entry { pn: 0, dn: INF, best, width, work });
    }
    Ok(h)
}

/// The format 3 checksum: a chain of mixes over the records' bytes, in file order.
fn record_hash(h: u64, r: &[u8; REC3]) -> u64 {
    let a = u64::from_le_bytes(r[..8].try_into().unwrap());
    let mut b = [0u8; 8];
    b[..REC3 - 8].copy_from_slice(&r[8..]);
    fmix64(fmix64(h ^ a).wrapping_add(u64::from_le_bytes(b)) ^ 0x5851_f42d_4c95_7f2d)
}

/// A format 3 proofs file for `proofs_diff`: its header, record count, and the table size it was saved from,
/// inferred from its order (`save_proofs_with` walks the table bucket by bucket, so a file from a table of 2^k
/// buckets is sorted by `(key >> 20) mod 2^k`, and, for files of more than a few records, by no other k).
struct ProofFile {
    path: String,
    head: [u8; HEAD3],
    n: usize,
    bits: u32,
}

/// The bucket of `key` in a table of 2^`bits` buckets (`Table::base` without the slot factor).
fn bucket_of(key: u64, bits: u32) -> u64 {
    (key >> 20) & ((1u64 << bits) - 1)
}

const DIFF_MIN_BITS: u32 = 10;
const DIFF_MAX_BITS: u32 = 34;

fn rec_key(r: &[u8; REC3]) -> u64 {
    u64::from_le_bytes(r[..8].try_into().unwrap())
}

impl ProofFile {
    /// Reads the whole file once: checks the magic, length, checksum and trailer, and finds the table sizes whose
    /// bucket order the file follows (the largest one is taken).
    fn check(path: &str) -> std::io::Result<ProofFile> {
        use std::io::Read;
        let invalid = |what: String| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{path} {what}"));
        let file = open_for_load(path)?;
        let len = file.metadata()?.len();
        let mut f = std::io::BufReader::with_capacity(1 << 20, file);
        let mut magic = [0u8; 8];
        f.read_exact(&mut magic)?;
        let fixed = (8 + HEAD3 + 16) as u64;
        if &magic != PROOFS_MAGIC3 || len < fixed || (len - fixed) % REC3 as u64 != 0 {
            return Err(invalid("is not a format 3 proofs file".into()));
        }
        let n = ((len - fixed) / REC3 as u64) as usize;
        let mut head = [0u8; HEAD3];
        f.read_exact(&mut head)?;
        if !crate::hygiene::tag_known(u16::from_le_bytes([head[6], head[7]])) {
            return Err(invalid("has a header this prover does not know: no diff".into()));
        }
        let mut h = head_hash(&head);
        // ok[k]: the file is in the bucket order of 2^k buckets so far
        let mut ok = [true; DIFF_MAX_BITS as usize + 1];
        let mut last = [0u64; DIFF_MAX_BITS as usize + 1];
        let mut r = [0u8; REC3];
        for _ in 0..n {
            f.read_exact(&mut r)?;
            h = record_hash(h, &r);
            let key = rec_key(&r);
            for k in DIFF_MIN_BITS..=DIFF_MAX_BITS {
                if ok[k as usize] {
                    let b = bucket_of(key, k);
                    if b < last[k as usize] {
                        ok[k as usize] = false;
                    }
                    last[k as usize] = b;
                }
            }
        }
        let mut t = [0u8; 16];
        f.read_exact(&mut t)?;
        let count = u64::from_le_bytes(t[..8].try_into().unwrap());
        if count != n as u64 || u64::from_le_bytes(t[8..].try_into().unwrap()) != h {
            return Err(invalid("fails its checksum: no diff".into()));
        }
        let bits = (DIFF_MIN_BITS..=DIFF_MAX_BITS)
            .rev()
            .find(|&k| ok[k as usize])
            .ok_or_else(|| invalid("is in the bucket order of no table size: no diff".into()))?;
        Ok(ProofFile { path: path.to_string(), head, n, bits })
    }
    /// the file's mode tag (`hygiene`; 0: untagged)
    fn tag(&self) -> u16 {
        u16::from_le_bytes([self.head[6], self.head[7]])
    }
    fn read_at(&self, f: &mut std::fs::File, i: usize) -> std::io::Result<[u8; REC3]> {
        use std::io::{Read, Seek, SeekFrom};
        f.seek(SeekFrom::Start((8 + HEAD3 + i * REC3) as u64))?;
        let mut r = [0u8; REC3];
        f.read_exact(&mut r)?;
        Ok(r)
    }
    /// The file's runs in the bucket order of 2^`k` buckets (k <= self.bits): records whose bucket of 2^self.bits
    /// has the same top self.bits - k bits are contiguous and sorted by the bucket of 2^k. Run boundaries by binary
    /// search over the records.
    fn runs(&self, k: u32) -> std::io::Result<Vec<(usize, usize)>> {
        let parts = 1u64 << (self.bits - k);
        if parts == 1 {
            return Ok(vec![(0, self.n)]);
        }
        let mut f = open_for_load(&self.path)?;
        let mut starts = Vec::with_capacity(parts as usize + 1);
        for p in 0..parts {
            // first record whose top part is >= p
            let (mut lo, mut hi) = (0usize, self.n);
            while lo < hi {
                let mid = (lo + hi) / 2;
                if bucket_of(rec_key(&self.read_at(&mut f, mid)?), self.bits) >> k < p {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            starts.push(lo);
        }
        starts.push(self.n);
        Ok(starts.windows(2).map(|w| (w[0], w[1])).filter(|(a, b)| a < b).collect())
    }
    /// A reader of records [from, to), checked to be in the bucket order of 2^`k` buckets.
    fn range(&self, from: usize, to: usize, k: u32, buf: usize) -> std::io::Result<RunReader> {
        use std::io::{Seek, SeekFrom};
        let mut file = open_for_load(&self.path)?;
        file.seek(SeekFrom::Start((8 + HEAD3 + from * REC3) as u64))?;
        Ok(RunReader { path: self.path.clone(), f: std::io::BufReader::with_capacity(buf, file), left: to - from, k, last: 0 })
    }
}

struct RunReader {
    path: String,
    f: std::io::BufReader<std::fs::File>,
    left: usize,
    k: u32,
    last: u64,
}

impl RunReader {
    fn next(&mut self) -> std::io::Result<Option<([u8; REC3], u64)>> {
        use std::io::Read;
        if self.left == 0 {
            return Ok(None);
        }
        let mut r = [0u8; REC3];
        self.f.read_exact(&mut r)?;
        self.left -= 1;
        let b = bucket_of(rec_key(&r), self.k);
        if b < self.last {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("{} is out of bucket order inside a run: no diff", self.path),
            ));
        }
        self.last = b;
        Ok(Some((r, b)))
    }
}

/// Counts of a `proofs_diff`.
#[derive(Debug, Clone, Copy)]
pub struct ProofsDiff {
    pub input: usize,
    pub kept: usize,
    pub dropped: usize,
    pub input_bits: u32,
    pub merge_bits: u32,
    /// the diff's mode tag (`hygiene`): the input's, with its tagged bases' assumption bits (0: untagged input)
    pub mode: u16,
}

/// Writes `out`: the records of the format 3 file `input` that are not in any of the `bases` files byte for byte
/// (same key, best move, work and tag), in `input`'s order, under `input`'s header, with a new count and checksum.
/// A run's complete proofs file holds every seed it loaded, so its diff against the seed files is the run's own
/// proofs; the diff plus the bases hold every record of the input (a diff file is complete only together with its
/// bases, and a run must load both). The files may come from tables of different sizes: each file's table size is
/// inferred from its bucket order (checked over every record, with its checksum, before anything is compared), the
/// merge goes in the bucket order of the smallest table, and a file from a larger table is read as the runs that
/// follow that order. Nothing is written over `out` unless everything checks (tmp + rename).
///
/// Mode tags (`hygiene`): a diff of an untagged input keeps its header byte for byte. A tagged input's tag is
/// kept, plus the assumption bits of its tagged bases (not their key family), so a diff, which is complete only
/// with its bases, never reads as stricter than they are; a base of the other key family (`LATTICE_KEYS`), or a
/// non-strict base of a strict input (a strict run never loaded it, so their common records are a coincidence and
/// the diff would need a non-strict base to be complete), is refused.
pub fn proofs_diff(input: &str, bases: &[String], out: &str) -> std::io::Result<ProofsDiff> {
    use crate::hygiene::{ASSUMED, LATTICE_KEYS, mode_text};
    use std::io::Write;
    let inp = ProofFile::check(input)?;
    let bs: Vec<ProofFile> = bases.iter().map(|p| ProofFile::check(p)).collect::<Result<_, _>>()?;
    let tin = inp.tag();
    let mut tout = tin;
    for b in &bs {
        let tb = b.tag();
        if tin == 0 || tb == 0 {
            continue;
        }
        if (tb & LATTICE_KEYS) != (tin & LATTICE_KEYS) {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("{} holds table keys of another family than {input} (lattice-canonical in one, board-canonical in the other): no diff", b.path),
            ));
        }
        if tin & ASSUMED == 0 && tb & ASSUMED != 0 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!(
                    "{input} is tagged strict and the base {} is tagged {}: a strict run never loaded it, so their common records are a coincidence, and the diff would need a non-strict base to be complete. No diff",
                    b.path,
                    mode_text(Some(tb))
                ),
            ));
        }
        tout |= tb & ASSUMED & !LATTICE_KEYS;
    }
    let mut head = inp.head;
    head[6..8].copy_from_slice(&tout.to_le_bytes());
    let k = bs.iter().map(|b| b.bits).chain(std::iter::once(inp.bits)).min().unwrap();
    let in_runs = inp.runs(k)?;
    let base_runs: Vec<Vec<(usize, usize)>> = bs.iter().map(|b| b.runs(k)).collect::<Result<_, _>>()?;
    let nreaders: usize = base_runs.iter().map(|r| r.len()).sum();
    if nreaders > 4096 {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("the bases would need {nreaders} run readers (table sizes too far apart): no diff"),
        ));
    }
    let buf = if nreaders > 64 { 1 << 14 } else { 1 << 18 };
    let tmp = format!("{out}.tmp");
    let mut o = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp)?);
    o.write_all(PROOFS_MAGIC3)?;
    o.write_all(&head)?;
    let mut h = head_hash(&head);
    let (mut kept, mut dropped, mut seen) = (0usize, 0usize, 0usize);
    for &(from, to) in &in_runs {
        // fresh base readers for every run of the input (each input run starts again at the lowest bucket)
        let mut rd: Vec<RunReader> = Vec::with_capacity(nreaders);
        for (b, runs) in bs.iter().zip(&base_runs) {
            for &(s, e) in runs {
                rd.push(b.range(s, e, k, buf)?);
            }
        }
        let mut peek: Vec<Option<([u8; REC3], u64)>> = Vec::with_capacity(rd.len());
        for r in rd.iter_mut() {
            peek.push(r.next()?);
        }
        let mut ir = inp.range(from, to, k, 1 << 20)?;
        let mut cur: Vec<[u8; REC3]> = Vec::new();
        let mut cur_bucket = u64::MAX;
        while let Some((r, b)) = ir.next()? {
            seen += 1;
            if b != cur_bucket {
                cur.clear();
                cur_bucket = b;
                for (j, reader) in rd.iter_mut().enumerate() {
                    while let Some((x, xb)) = peek[j] {
                        if xb > b {
                            break;
                        }
                        if xb == b {
                            cur.push(x);
                        }
                        peek[j] = reader.next()?;
                    }
                }
            }
            if cur.contains(&r) {
                dropped += 1;
            } else {
                h = record_hash(h, &r);
                o.write_all(&r)?;
                kept += 1;
            }
        }
    }
    if seen != inp.n {
        return Err(std::io::Error::other(format!("{input}: read {seen} of {} records: no diff", inp.n)));
    }
    o.write_all(&(kept as u64).to_le_bytes())?;
    o.write_all(&h.to_le_bytes())?;
    o.into_inner().map_err(|e| e.into_error())?.sync_all()?;
    std::fs::rename(&tmp, out)?;
    Ok(ProofsDiff { input: seen, kept, dropped, input_bits: inp.bits, merge_bits: k, mode: tout })
}

#[cfg(test)]
mod table_tests {
    use super::*;

    /// A slot torn between two writes (the key word of entry A, the data words of entry B, another position in
    /// the same slot) must not read as A, even when A's and B's data words have equal xor (which the old
    /// key ^ d1 ^ d2 check accepted).
    #[test]
    fn torn_slot_is_rejected() {
        let t = Table::with_bytes(1 << 16);
        let ka = 0x1234_5678_9abc_def0u64;
        let a = Entry { pn: 7, dn: 9, best: 40, width: 6, work: 100 };
        // B: a proof whose data words xor to the same value as A's
        let (a1, a2) = Wide::pack(&a);
        let b1 = Wide::pack(&Entry { pn: 0, dn: INF, best: 0, width: ANYW, work: 0 }).0;
        let b2 = a1 ^ a2 ^ b1;
        assert_eq!(a1 ^ a2, b1 ^ b2);
        t.put(ka, a);
        let i = t.base::<Wide>(ka);
        assert!(t.get(ka).is_some_and(|e| e.pn == 7 && e.dn == 9 && e.best == 40));
        t.w[i + 1].store(b1, Relaxed);
        t.w[i + 2].store(b2, Relaxed);
        assert!(t.get(ka).is_none(), "torn slot accepted: {:?}", t.get(ka));
        // half of a rewrite of the same position: the new d1 with the old d2 and key word
        let t = Table::with_bytes(1 << 16);
        t.put(ka, a);
        t.w[i + 1].store(Wide::pack(&Entry { pn: 0, ..a }).0, Relaxed);
        assert!(t.get(ka).is_none());
    }

    /// Compact slots (feature `tt16`): every field and the full 64-bit key come back (each key bit is checked,
    /// proof files get whole keys), torn slots are refused, and `POLICY_AGED` makes the table wide.
    #[cfg(feature = "tt16")]
    #[test]
    fn compact_slots() {
        use slots::{work_code, work_value};
        let mut t = Table::with_bytes(256 << 20);
        assert!(t.compact && t.bytes() == 256 << 20 && Table::actual_bytes(256 << 20) == 256 << 20);
        assert!(!Table::with_bytes(255 << 20).compact);
        let keys: Vec<u64> = (0..3000u64).map(|i| fmix64(i + 1)).collect();
        let entry = |n: usize| Entry {
            pn: if n % 3 == 0 { 0 } else { INF - n as u32 },
            dn: if n % 3 == 0 { INF } else { (n as u32 * 7919) % INF },
            best: if n % 5 == 0 { NOMOVE } else { (n % 625) as u16 },
            width: (n % 256) as u8,
            work: (n as u32).wrapping_mul(2_654_435_761),
        };
        for (n, &k) in keys.iter().enumerate() {
            let e = entry(n);
            t.put(k, e);
            let g = t.get(k).expect("stored");
            assert_eq!((g.pn, g.dn, g.best, g.width, g.work), (e.pn, e.dn, e.best, e.width, work_value(work_code(e.work))));
            for bit in 0..64 {
                assert!(t.get(k ^ 1 << bit).is_none(), "key {k:x} bit {bit}");
            }
        }
        let mut proofs = Vec::new();
        t.each_proof(|k, e| proofs.push((k, e.best)));
        proofs.sort();
        let mut want: Vec<(u64, u16)> = keys.iter().enumerate().filter(|(n, _)| n % 3 == 0).map(|(n, &k)| (k, entry(n).best)).collect();
        want.sort();
        assert_eq!(proofs, want);
        // torn slots: word A of one write with word B of another (another position, or a rewrite of the same one)
        let ka = keys[1];
        let i = t.base::<Compact>(ka);
        assert!(t.get(ka).is_some() && Compact::is(Compact::load(&t.w, i), ka));
        let scratch = Slots::zeroed(2);
        Compact::store(&scratch, 0, ka ^ 1 << 63, &entry(2), 0);
        let (a0, b0) = Compact::load(&t.w, i);
        t.w[i + 1].store(scratch[1].load(Relaxed), Relaxed);
        assert!(t.get(ka).is_none());
        t.w[i + 1].store(b0, Relaxed);
        Compact::store(&scratch, 0, ka, &Entry { pn: 0, dn: INF, ..entry(1) }, 0);
        t.w[i].store(scratch[0].load(Relaxed), Relaxed);
        assert!(t.get(ka).is_none());
        t.w[i].store(a0, Relaxed);
        assert!(t.get(ka).is_some());
        t.set_policy(POLICY_AGED);
        assert!(!t.compact && t.get(ka).is_none() && t.bytes() == Table::bucket_count(256 << 20) * 96);
    }
}

#[derive(Default, Debug, Clone)]
pub struct DfpnStats {
    pub mid_calls: u64,
    pub full_width: u64,
    pub zone_nodes: u64,
    pub forced_nodes: u64,
    pub pass_tries: u64,
    pub pass_proven: u64,
    pub sim_tries: u64,
    pub sim_hits: u64,
    pub sim_nodes: u64,
    pub mcache_hits: u64,
    /// replay failures: budget, template position not proven in the table, template leaf not a win here, the
    /// attacker's move unavailable, a defender reply not covered
    pub sim_fail: [u64; 5],
    /// time in ms: terminal tests, attacker move lists, defender move lists, child set-up
    pub ms: [u64; 4],
    pub widenings: u64,
    /// replay steps by the replay's outcome: replayed, failed for good, failed on the replay budget, cut off by
    /// the search's own budget
    pub sim_steps: [u64; 4],
    /// pass-stage replays skipped because the failure memo holds them; failures written to the memo
    pub memo_hits: u64,
    pub memo_stores: u64,
    /// pass stages that stopped replaying by the give-up rule, and the open replies they left unreplayed
    pub sim_giveups: u64,
    pub sim_skipped: u64,
    /// attacker move lists: restricted because the defender wins by continuous fours after an attacker pass
    /// ("must defend"), and tactical moves kept outside the width
    pub must_defend: u64,
    pub kept: u64,
    /// continuous-four wins of `terminal` at attacker nodes, and those whose proof uses a capture threat (or a
    /// capture that leaves a threat); quiet defender nodes whose zone came from such a win
    pub vcf_wins: u64,
    pub vcf_ct_wins: u64,
    pub zone_ct: u64,
    /// forced nodes (of `forced_nodes`) where the threat was a capture win, not a four
    pub capture_forced: u64,
    /// replays that failed with budget left, by the root cause on the template's own line (the failure the
    /// direct counterparts ran into, not the fallbacks'): see `SIM_CAUSES`
    pub sim_cause: [u64; NCAUSE],
    /// the same failures by how many plies below the replay's root the cause was (15: 15 or more)
    pub sim_cause_depth: [u64; 16],
    /// failures whose cause is an uncovered defender reply (causes 1, 2, 9): the reply's Chebyshev distance to
    /// the nearest cell where the real position differs from the template (9: 9 or more), the real defender
    /// node's kind (forced, zone, full width), and whether the template's cached move list held the reply (no,
    /// yes, list not cached)
    pub uncov_dist: [u64; 10],
    pub uncov_kind: [u64; 3],
    pub uncov_listed: [u64; 3],
    /// proof transfer (`zone`): checks that passed the stone test and read a template's zone, and those that
    /// proved the position; replies proven so at the pass stage
    pub transfer_tries: u64,
    pub transfer_hits: u64,
    pub pass_transfers: u64,
    /// transfer attempts that failed: the boards differ by more than extra defender stones, a stone in an extra
    /// stone's shadow, the template's proof has no zone, the zone meets a shadow
    pub transfer_why: [u64; 4],
    /// transfers made by site (`zone::SITE_PASS` ...), with two or more extra stones, and from a template itself
    /// proven by transfer (tries that read a zone, transfers)
    pub transfer_site: [u64; 3],
    pub transfer_multi: u64,
    pub transfer_chained: [u64; 2],
    /// proof zones: walks of a template's proof, those that found a zone, zones read from the memo, walk steps
    pub zone_walks: u64,
    pub zone_found: u64,
    pub zone_memo: u64,
    pub zone_steps: u64,
    /// cells of the zones found (sum), and zone nodes whose list did not hold its VCF win's empty cells again
    pub zone_cells: u64,
    pub zone_uncovered: u64,
    /// zone walks that met a node of the proof with no proven entry (not proven yet, evicted, or a regenerated
    /// list that differs): not memoized for good, tried again later (`zone::ZONE_RETRY`)
    pub zone_missing: u64,
    /// zone-walk nodes given no zone because their continuous fours use capture threats or captures as attacker
    /// moves, or the node is forced by a capture win (the transfer lemma covers fours only; zone.rs)
    pub zone_capture: u64,
    /// Wide-node bookkeeping counters (always on; `ProveOpts::wide_node`, docs/lab/widenode.md). The re-reads of
    /// open children in `mid()`'s loop: probes, probes that found the child decided, time in the re-reads (ns)
    pub wn_reread: u64,
    pub wn_reread_hit: u64,
    pub wn_reread_ns: u64,
    /// attacker node entries past set-up, and those where a child outside the active widening slice was proven
    /// while the slice was not (fix 2)
    pub wn_or_entries: u64,
    pub wn_or_outside: u64,
    /// defender node entries past set-up; their children set up; of those decided at set-up; children searched (a
    /// MID call from that frame, once per child per entry); set-up time at defender nodes (ns)
    pub wn_and_entries: u64,
    pub wn_and_setup: u64,
    pub wn_and_decided: u64,
    pub wn_and_searched: u64,
    pub wn_and_setup_ns: u64,
    /// the same for wide defender nodes (`WIDE_MIN` children or more), and wide entries that returned from the
    /// pass stage (before any child was needed)
    pub wn_wide_entries: u64,
    pub wn_wide_setup: u64,
    pub wn_wide_decided: u64,
    pub wn_wide_searched: u64,
    pub wn_wide_passret: u64,
    /// fix 4: chunks set up after the first, children never set up when their frame returned
    pub wn_lazy_chunks: u64,
    pub wn_lazy_saved: u64,
    /// fix 8: cache hits and misses (wide entries), children taken from the cache as decided (no make, no probe)
    /// and as open (a probe, no make)
    pub wn_cache_hits: u64,
    pub wn_cache_misses: u64,
    pub wn_cache_decided: u64,
    pub wn_cache_open: u64,
    /// `WN_FILTER`: open children not probed because their bucket's decided-store epoch had not moved
    pub wn_filter_skip: u64,
    /// RZS (`ProveOpts::rzs`, `rzs_census`): pass proofs met at pass stages, once per template, by the kind of
    /// their zone (`zone::RZS_KINDS`)
    pub rzs_kind: [u64; zone::NKIND],
    /// quiet full-width nodes met by zone walks under the RZS rule: zoned; their replies outside the pass proof's
    /// zone (covered by it) and inside it (walked)
    pub rzs_quiet: [u64; 3],
    /// open replies at the pass stages of classified templates (once per template), by the reply's distance to
    /// the nearest stone (1-2, 3-4, 5-6, 7+); those the zone covers; those at templates with a zone
    pub rzs_open: [u64; 4],
    pub rzs_cov: [u64; 4],
    pub rzs_zoned_open: [u64; 4],
    /// census: replay steps at pass stages on replies the zone covers, and on every reply; replays of covered
    /// replies proven, tried
    pub rzs_steps: [u64; 2],
    pub rzs_rep: [u64; 2],
    /// census: zone-walk steps (not counted as MID calls)
    pub rzs_walk_steps: u64,
    /// RZS: transfers made from a zone with a quiet layer (`Zone::q` = 1)
    pub rzs_layered: u64,
    /// RZS: transfer tries whose template has no zone, by why (`zone::RZS_KINDS`)
    pub rzs_nozone: [u64; zone::NKIND],
    /// RZS: zone walks that met a missing entry, by cause (`zone::MISS_KINDS`): a fresh walk step, and a pass
    /// proof classified as a missing entry (`rzs_kind`)
    pub rzs_miss: [u64; zone::NMISS],
    pub rzs_miss_kind: [u64; zone::NMISS],
    /// RZS: zones of positions proven by transfer found in the table's shared memo (another search's transfer)
    pub rzs_shared_hits: u64,
    /// survey (`ProveOpts::rzs_survey`): classified pass proofs with a zone, by quiet layers (0, 1, 2, 3+) and
    /// whether a capture node was walked through (index 2 q + ct)
    pub rzs_survey: [u64; 8],
    /// threat-space pre-check (`ProveOpts::tss`): searches, those that found a line, their nodes; sub-search
    /// proofs tried and made, and their MID calls (included in `mid_calls`); lines put first in a list
    pub tss_calls: u64,
    pub tss_found: u64,
    pub tss_nodes: u64,
    pub tss_tries: u64,
    pub tss_proven: u64,
    pub tss_mids: u64,
    pub tss_first: u64,
    /// microseconds in threat-space searches (the pre-check's and its sub-search's), and in the sub-searches
    pub tss_us: u64,
    pub tss_sub_us: u64,
    /// attacker move lists given a template move first (`ProveOpts::stone_hint`)
    pub stone_hints: u64,
    /// B1 profile (src/ib.rs, `--ib-profile`): by defender node kind (forced, zone, quiet), the move lists `--near`
    /// cut, the replies it dropped and the replies kept (every list of that kind)
    pub ib_near: [[u64; 3]; 3],
    /// lattice stabilizers computed at move generation, and their time (ns)
    pub ib_stab: [u64; 2],
    /// time in replays (us): the pass stage's, and `replay` (the tree's)
    pub sim_us: [u64; 2],
}

impl DfpnStats {
    /// The wide-node counters, one line.
    pub fn wide_text(&self) -> String {
        let pct = |a: u64, b: u64| if b == 0 { 0.0 } else { 100.0 * a as f64 / b as f64 };
        format!(
            "wide-node counters: re-reads {} ({} changed a child, {:.3}%; {:.1} s); attacker entries {} (child outside the slice proven: {}, {:.3}%); defender entries {} (children set up {}, decided at set-up {}, searched {}; set-up {:.1} s); wide entries {} (set up {}, decided {}, searched {}, returned in the pass stage {}); lazy chunks {}, never set up {}; cache hits {} misses {}, children from it decided {} open {}; re-reads skipped by the epoch filter {}; child set-up at all nodes {:.1} s",
            self.wn_reread,
            self.wn_reread_hit,
            pct(self.wn_reread_hit, self.wn_reread),
            self.wn_reread_ns as f64 / 1e9,
            self.wn_or_entries,
            self.wn_or_outside,
            pct(self.wn_or_outside, self.wn_or_entries),
            self.wn_and_entries,
            self.wn_and_setup,
            self.wn_and_decided,
            self.wn_and_searched,
            self.wn_and_setup_ns as f64 / 1e9,
            self.wn_wide_entries,
            self.wn_wide_setup,
            self.wn_wide_decided,
            self.wn_wide_searched,
            self.wn_wide_passret,
            self.wn_lazy_chunks,
            self.wn_lazy_saved,
            self.wn_cache_hits,
            self.wn_cache_misses,
            self.wn_cache_decided,
            self.wn_cache_open,
            self.wn_filter_skip,
            self.ms[3] as f64 / 1e6
        )
    }
    /// The B1 profile (`--ib-profile`), one line.
    pub fn ib_profile_text(&self) -> String {
        let k = &self.ib_near;
        format!(
            "B1 profile: {} MID calls; defender lists forced {} zone {} quiet {}; --near cut lists forced {} zone {} quiet {}, dropped forced {} zone {} quiet {}, kept forced {} zone {} quiet {}; pass stages {} tried, {} proven; replays {} tried {} proven ({} gave up, {} replies left), {} steps, pass-stage replays {:.1} s, tree replays {:.1} s; terminal {:.1} s, attacker lists {:.1} s, defender lists {:.1} s, child set-up {:.1} s; move-list cache hits {}; lattice stabilizers {} ({:.2} s)",
            self.mid_calls,
            self.forced_nodes,
            self.zone_nodes,
            self.full_width,
            k[0][0],
            k[1][0],
            k[2][0],
            k[0][1],
            k[1][1],
            k[2][1],
            k[0][2],
            k[1][2],
            k[2][2],
            self.pass_tries,
            self.pass_proven,
            self.sim_tries,
            self.sim_hits,
            self.sim_giveups,
            self.sim_skipped,
            self.sim_nodes,
            self.sim_us[0] as f64 / 1e6,
            self.sim_us[1] as f64 / 1e6,
            self.ms[0] as f64 / 1e6,
            self.ms[1] as f64 / 1e6,
            self.ms[2] as f64 / 1e6,
            self.ms[3] as f64 / 1e6,
            self.mcache_hits,
            self.ib_stab[0],
            self.ib_stab[1] as f64 / 1e9
        )
    }
    /// Adds the wide-node counters of `o` (for totals over searches).
    pub fn add_wide(&mut self, o: &DfpnStats) {
        self.wn_reread += o.wn_reread;
        self.wn_reread_hit += o.wn_reread_hit;
        self.wn_reread_ns += o.wn_reread_ns;
        self.wn_or_entries += o.wn_or_entries;
        self.wn_or_outside += o.wn_or_outside;
        self.wn_and_entries += o.wn_and_entries;
        self.wn_and_setup += o.wn_and_setup;
        self.wn_and_decided += o.wn_and_decided;
        self.wn_and_searched += o.wn_and_searched;
        self.wn_and_setup_ns += o.wn_and_setup_ns;
        self.wn_wide_entries += o.wn_wide_entries;
        self.wn_wide_setup += o.wn_wide_setup;
        self.wn_wide_decided += o.wn_wide_decided;
        self.wn_wide_searched += o.wn_wide_searched;
        self.wn_wide_passret += o.wn_wide_passret;
        self.wn_lazy_chunks += o.wn_lazy_chunks;
        self.wn_lazy_saved += o.wn_lazy_saved;
        self.wn_cache_hits += o.wn_cache_hits;
        self.wn_cache_misses += o.wn_cache_misses;
        self.wn_cache_decided += o.wn_cache_decided;
        self.wn_cache_open += o.wn_cache_open;
        self.wn_filter_skip += o.wn_filter_skip;
        for k in 0..4 {
            self.ms[k] += o.ms[k];
        }
    }
}

/// `ProveOpts::wide_node` bits (docs/lab/widenode.md): re-read a rotating slice of open children per turn
pub const WN_ROTATE: u8 = 1;
/// a table-proven attacker move outside the active widening slice proves its node
pub const WN_OUTSIDE: u8 = 2;
/// set up a wide defender node's replies lazily (after its pass stage, in chunks, the rest as one remainder child)
pub const WN_LAZY: u8 = 4;
/// cache wide defender nodes' child keys and proven children
pub const WN_CACHE: u8 = 8;
/// set up children with light makes
pub const WN_LIGHT: u8 = 16;
/// set up a wide defender node's replies only after its pass stage (all at once; `WN_LAZY` does this too)
pub const WN_DEFER: u8 = 32;
/// re-read an open child only when its bucket's decided-store epoch moved since it was read (`Table::dec`): the
/// same re-reads' results as reading every open child every turn, without the table probes (takes precedence over
/// `WN_ROTATE`)
pub const WN_FILTER: u8 = 64;
/// `WN_LAZY`: price each reply not set up yet at 1, a fresh reply's proof number (as if it were set up and still
/// unread), instead of the mean proof number of the open replies set up
pub const WN_REM1: u8 = 128;
/// defender nodes with at least this many children are wide (counters, `WN_LAZY`, `WN_CACHE`)
const WIDE_MIN: usize = 64;
/// `WN_ROTATE`: open children re-read per turn
const ROT_N: usize = 32;
/// `WN_LAZY`: replies set up per chunk
const LAZY_CHUNK: usize = 48;
/// `WN_CACHE`: wide nodes the cache holds before it is cleared
const WCACHE_MAX: usize = 4096;
/// `WN_LAZY`: the remainder child's index in `mid()`'s choice
const REM: usize = usize::MAX - 1;
/// `WN_CACHE` child states: not known, open (not decided at once; key known), proven (a fact), a defender win at
/// once (a fact)
const CS_NONE: u8 = 0;
const CS_OPEN: u8 = 1;
const CS_PROVEN: u8 = 2;
const CS_LOST: u8 = 3;

/// `WN_CACHE`: what a wide defender node's last frame knew about its children, by the index in its move list.
struct WideEntry {
    mv: Vec<u16>,
    keys: Vec<u64>,
    state: Vec<u8>,
}

/// B14 counters (`ProveOpts::b14`), over every search of the process: zone nodes searched again, searches,
/// lines found, nodes with at least one more line, nodes whose list shrank, list sizes before and after (sums of
/// legal replies: the one-zone list, the narrowed one), empty zone intersections, nodes left with no reply
/// (proven at once), continuous-four nodes searched, microseconds (wall clock).
pub static B14: [AtomicU64; 11] = [const { AtomicU64::new(0) }; 11];

/// Replay fixes 4 and 5 (docs/lab/e7-replay-diagnosis.md), over every search of the process: unplayable template
/// counterparts looked up as the target's own child (`ProveOpts::own_child`) and the ones the table held proven;
/// plain replays run with repairs (`ProveOpts::replay_repair`) and the ones that proved their target; inside
/// those, repairs, the ones that proved their position and their MID calls, and own-pass-proof replays and their
/// hits (a twin replay's repairs are counted in `twin::COUNTERS`); attacker nodes saved by a repair after their
/// child walk failed (`ProveOpts::replay_repair_or`).
pub static REPLAY_FIX: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];

/// One line on the replay-fix counters (`REPLAY_FIX`), for run summaries.
pub fn replay_fix_report() -> String {
    let v: Vec<u64> = REPLAY_FIX.iter().map(|x| x.load(Relaxed)).collect();
    format!(
        "replay fixes: own child looked up {} times, proven {}; replays with repairs {}, proven {}; repairs {}/{} proven ({} MID calls), own pass proof {}/{}; attacker nodes repaired after a failed walk {}",
        v[0], v[1], v[2], v[3], v[5], v[4], v[6], v[8], v[7], v[9]
    )
}

/// One line on the B14 counters (`B14`), for run summaries.
pub fn b14_report() -> String {
    let v: Vec<u64> = B14.iter().map(|x| x.load(Relaxed)).collect();
    let n = v[0].max(1) as f64;
    format!(
        "b14: {} zone nodes searched again; {} searches, {} more lines found; second line at {} nodes ({:.1}%), list narrowed at {} ({:.1}%); list {:.2} -> {:.2} replies on average; {} empty zone intersections, {} nodes proven at once (no reply left); {} VCF nodes, {:.1} s",
        v[0],
        v[1],
        v[2],
        v[3],
        100.0 * v[3] as f64 / n,
        v[4],
        100.0 * v[4] as f64 / n,
        v[5] as f64 / n,
        v[6] as f64 / n,
        v[7],
        v[8],
        v[9],
        v[10] as f64 / 1e6
    )
}

/// Root causes of failed replays (`DfpnStats::sim_cause`).
pub const SIM_CAUSES: [&str; NCAUSE] = [
    "budget",
    "reply not in the template's list",
    "template child not proven (listed or list unknown)",
    "template leaf not a win here",
    "attacker move unavailable",
    "template game over, real not",
    "real position a stored defender win",
    "defender wins at once here",
    "depth limit",
    "reply not playable in the template",
    "template node proven by transfer (no tree)",
];
pub const NCAUSE: usize = 11;

/// Where a replay failed, as `simulate` reports it to its caller (kept in `Dfpn::sim_last`).
#[derive(Clone, Copy, Debug)]
struct SimCause {
    kind: u8,
    /// plies below the replay's root
    depth: usize,
    /// for an uncovered reply: distance to the nearest differing cell, real node kind, listed in template
    dist: u8,
    node: u8,
    listed: u8,
}

/// How a replay ended (see `Dfpn::sim_counted`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Replay {
    Proven,
    /// failed with budget left: the template does not cover this position
    Failed,
    /// ran out of the replay budget
    Budget,
    /// the search's own budget ran out (or it was stopped) during the replay
    Stopped,
}

/// Bits of the failure memo's entries holding the replay budget the failure was found with (all ones: failed
/// with budget left, so no budget helps); the high bits hold the rest of the replay's hash.
const MEMO_BUDGET_BITS: u32 = 24;
const MEMO_FOREVER: u64 = (1 << MEMO_BUDGET_BITS) - 1;

fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

pub struct Dfpn<'a> {
    /// the shared table, salted with this search's attacker
    tt: TableView<'a>,
    attacker: u8,
    pub o: ProveOpts,
    width: u8,
    pub limit: u64,
    pub stats: DfpnStats,
    vcf: Vcf,
    hid: Vcf,
    vct: Vct,
    win_hist: Vec<u32>,
    root_depth: usize,
    pub stop: Option<&'a std::sync::atomic::AtomicBool>,
    pub deadline: Option<std::time::Instant>,
    /// move lists by canonical key (cells in canonical orientation): df-pn re-enters positions many times, and
    /// each list costs several threat searches
    mcache: std::collections::HashMap<u64, (Vec<(u16, u32)>, bool)>,
    pub use_mcache: bool,
    /// a move-list cache shared with the other workers of a `dfpn-tree` run (`--par-moves`, par.rs; None: off),
    /// asked after `mcache` misses
    pub smoves: Option<&'a crate::par::SharedMoves>,
    engine: Option<Box<crate::search::Searcher>>,
    w: crate::eval::Weights,
    pub dbg: bool,
    /// failure memo of the pass stage: hashes of (reply position, template) replays that failed, so a
    /// re-entered quiet node does not replay them again. Direct-mapped and lossy; it only ever skips optional
    /// replays (a skipped reply is searched like any other), so a collision costs a replay, never soundness.
    fmemo: Vec<u64>,
    /// log2 of the memo's entries (0: no memo; at most 24)
    pub memo_bits: u32,
    /// also memoize replays that ran out of the replay budget (retried only with a larger budget)
    pub memo_budget: bool,
    /// the pass stage stops replaying at a node after `giveup.0` tries with fewer than one in `giveup.1`
    /// replayed (memoized failures count as tries)
    pub giveup: (u32, u32),
    /// attacker move ordering by playouts near the root (`--gpu-order`; rank.rs); None: off
    pub rank: Option<crate::rank::RankHook>,
    /// the cause of the last replay failure, and the depth of the replay's root (diagnostics only)
    sim_last: Option<SimCause>,
    sim_root: usize,
    /// the move that proved the replay's root (NOMOVE: proven some other way, e.g. by a repair), stored with the
    /// root by `replay` when repairs are on (the template's move may be unavailable or unchecked there)
    sim_best: u16,
    /// repairs inside plain replays (`set_repair`, fix 5), counted apart from a twin replay's (`REPLAY_FIX`)
    repair_plain: bool,
    /// zone walks by position as it stands (`zone::proof_zone`), and the zones of positions proven by transfer
    zones: std::collections::HashMap<u64, zone::Walked>,
    tzones: std::collections::HashMap<u64, zone::ZoneRef>,
    /// tests: the transfers made (`zone::TransferLog`)
    pub transfer_log: Option<zone::TransferLog>,
    /// `WN_CACHE`: wide defender nodes by the position as it stands (`keys[0]`, as the move cache)
    wcache: std::collections::HashMap<u64, WideEntry>,
    /// Gomoku mode's threat-space search (`ProveOpts::gomoku`), made on first use
    tss: Option<Box<crate::gomoku::Tss>>,
    /// why the last zone walk gave no zone (`zone::NZ_*`), and the templates already classified (`rzs_kind`)
    zfail_why: u8,
    rzs_seen: std::collections::HashSet<u64>,
    /// RZS diagnostics: why the last zone walk met a missing entry (`zone::MISS_KINDS`), and where (the moves)
    pub zmiss_why: u8,
    pub zmiss_at: Vec<u16>,
    /// the threat-space pre-check (`ProveOpts::tss`): its search, and its sub-search (made on first use)
    tss5: Option<Box<crate::tss::Tss>>,
    tss_sub: Option<Box<Dfpn<'a>>>,
    /// this search is a pre-check's sub-search: attacker moves are the threat-space search's winning first moves
    tss_only: bool,
    /// a pre-check sub-search's own entries (the shared table under another salt), see `look` / `put`
    aux: Option<TableView<'a>>,
    /// XORed into the move cache's keys: 0, or a salt of the probe in force while a replay runs with its own
    /// probe (`ProveOpts::replay_probe`), so lists made with one probe never answer for the other
    mc_salt: u64,
    /// also XORed into the move cache's keys: `ib::mc_salt()` when the search was made (0 in strict runs), so
    /// infinite-board (filtered) lists never answer for board ones in the same process, the `--par-moves` cache
    /// included. Invariant: a `Dfpn` used inside a board-mode stretch (`ib::set_board`, order.rs) is made inside it
    mc_ib: u64,
    /// `ProveOpts::stone_hint`: the defender stone the current job's template lacks (the reply of the AND node
    /// whose pass proof is the template); set by the proof tree around a job, None otherwise
    pub hint_stone: Option<u16>,
    /// stores go through `Table::put_soft` (set while `Dfpn::replay` runs with `ProveOpts::replay_soft`)
    soft_store: bool,
    /// the cell map of the mapped replay in progress (`Dfpn::replay_mapped`, twin.rs): real cells to the
    /// template's and back; None: the template is on the same cells (every other replay)
    cmap: Option<Box<crate::twin::CellMap>>,
    /// MID calls of a repair search inside the mapped replay in progress (`ProveOpts::twin_repair`); 0: no
    /// repairs (every other replay, and inside a repair)
    repair_nodes: u64,
    /// B14's continuous-four solver (its own failure table: its searches are restricted), made on first use
    b14v: Option<Box<Vcf>>,
}

/// Moves `h` (or the move of `moves` equivalent to it under the position's stabilizer `stab`) to the front of an
/// attacker move list with the best weight, adding it when absent (`ProveOpts::stone_hint`).
fn put_first(moves: &mut Vec<(u16, u32)>, h: u16, stab: &[usize]) {
    let t = tables();
    let rep = |c: u16| stab.iter().map(|&s| t.sym[s][c as usize]).min().unwrap_or(c);
    let i = moves.iter().position(|&(m, _)| if stab.len() <= 1 { m == h } else { rep(m) == rep(h) });
    let m = match i {
        Some(i) => moves.remove(i).0,
        None => h,
    };
    moves.insert(0, (m, 1));
}

/// Salt of a pre-check sub-search's own table entries (`Dfpn::aux`)
const TSS_SALT: u64 = 0x3c6e_f372_fe94_f82b;

/// Table width tag of the pre-check sub-search's open entries and disproofs (attacker moves restricted to
/// threat-space lines, so they do not hold for the main search's width)
const TSS_WIDTH: u8 = 252;


/// A best move as the table stores it (the canonical orientation; under `--lattice-sym` the lattice frame).
pub fn canon_move(pos: &Position, m: u16) -> u16 {
    if m == NOMOVE {
        m
    } else if crate::ib::lattice() {
        crate::ib::to_canon(pos, m, NOMOVE)
    } else {
        tables().sym[pos.canon_sym()][m as usize]
    }
}
/// The inverse of `canon_move`.
pub fn actual_move(pos: &Position, m: u16) -> u16 {
    if m == NOMOVE {
        m
    } else if crate::ib::lattice() {
        crate::ib::from_canon(pos, m, NOMOVE)
    } else {
        let t = tables();
        t.sym[t.sym_inv[pos.canon_sym()]][m as usize]
    }
}

/// Infinite-board mode (src/ib.rs): drops the defender's far replies (`--near`) and the attacker's (`--near-p1`,
/// A1c) and merges moves under the position's lattice stabilizer (`--lattice-sym`), counting all three. `kind`: the
/// defender list's kind (0 forced, 1 zone, 2 quiet; unused at attacker nodes); `ply`: plies below the job's root.
/// The tuning flags (`--near-quiet`, `--near-last`, `--lattice-plies`) are read here.
fn ib_filter(pos: &Position, or: bool, kind: usize, ply: usize, moves: &mut Vec<(u16, u32)>, st: &mut DfpnStats) {
    ib_filter_with(crate::ib::get(), pos, or, kind, ply, moves, st)
}

/// `ib_filter` with the options `o` instead of the process's (`Dfpn::box_lists`: the lists with and without a box).
fn ib_filter_with(o: crate::ib::IbOpts, pos: &Position, or: bool, kind: usize, ply: usize, moves: &mut Vec<(u16, u32)>, st: &mut DfpnStats) {
    use crate::ib::*;
    // `--box W` (A9): Player 1's moves everywhere, Player 2's quiet replies (captures kept), inside the box
    if o.box_w > 0 && ((or && !o.box_p2) || (!or && kind == 2)) {
        if or {
            moves.retain(|&(m, _)| in_box(m as usize, o.box_w));
        } else {
            let mut caps: Vec<u16> = Vec::new();
            kept_replies(pos, &mut caps);
            moves.retain(|&(m, _)| in_box(m as usize, o.box_w) || caps.contains(&m));
        }
    }
    // `--near-p1 D` (A1c): Player 1's moves within D of a stone, its captures and its winning move; the whole list
    // while Player 2 has a four or a capture-win threat. An attacker restriction: sound, it can only miss wins
    if or && near_p1_d() > 0 {
        match NearP1::at(pos) {
            Some(f) => {
                let n0 = moves.len();
                moves.retain(|&(m, _)| f.ok(pos, m as usize));
                NearP1::count(n0 - moves.len());
            }
            None => {
                P1_FORCED.fetch_add(1, Relaxed);
            }
        }
    }
    let nd = near_d();
    if !or && nd > 0 && (!o.near_quiet || kind == 2) {
        let n0 = moves.len();
        // `--near-quiet` and `--near-last`: the defender's captures are always kept
        let caps: Vec<u16> = if o.near_quiet || o.near_last > 0 || o.keep_counters {
            let mut v = Vec::new();
            kept_replies(pos, &mut v);
            v
        } else {
            Vec::new()
        };
        match near_mask(pos, nd, o.near_last) {
            Some(mask) => moves.retain(|&(m, _)| mask[m as usize] || caps.contains(&m)),
            None => moves.retain(|&(m, _)| is_near(pos, m as usize, nd) || caps.contains(&m)),
        }
        let k = (n0 - moves.len()) as u64;
        if k > 0 {
            NEAR_NODES.fetch_add(1, Relaxed);
            NEAR_SKIPPED.fetch_add(k, Relaxed);
            st.ib_near[kind][0] += 1;
            st.ib_near[kind][1] += k;
        }
        NEAR_KEPT.fetch_add(moves.len() as u64, Relaxed);
    }
    if !or {
        st.ib_near[kind][2] += moves.len() as u64;
    }
    if o.lattice && (o.lattice_plies < 0 || ply <= o.lattice_plies as usize) {
        let t0 = std::time::Instant::now();
        let stab = stabilizer(pos);
        st.ib_stab[0] += 1;
        st.ib_stab[1] += t0.elapsed().as_nanos() as u64;
        if stab.len() > 1 {
            let n0 = moves.len();
            let mut seen: Vec<usize> = Vec::new();
            if o.rep_centre {
                // `--lattice-rep-centre`: each class is played as its member nearest the centre, at the list place
                // of its first member
                let mut out: Vec<(u16, u32)> = Vec::with_capacity(moves.len());
                for &(m, w) in moves.iter() {
                    let r = rep_centre(&stab, m as usize);
                    if !seen.contains(&r) {
                        seen.push(r);
                        out.push((if pos.is_legal(r) { r as u16 } else { m }, w));
                    }
                }
                *moves = out;
            } else {
                moves.retain(|&(m, _)| {
                    let r = rep(&stab, m as usize);
                    if seen.contains(&r) {
                        false
                    } else {
                        seen.push(r);
                        true
                    }
                });
            }
            if stab.len() > pos.stabilizer().len() {
                LAT_NODES.fetch_add(1, Relaxed);
                LAT_MERGED.fetch_add((n0 - moves.len()) as u64, Relaxed);
            }
        }
    }
}

struct Child {
    mv: u16,
    /// searched from this frame (counters)
    searched: bool,
    /// decided at once at set-up (`CS_PROVEN`, `CS_LOST`) or not (`CS_NONE`): facts of the position
    fact: u8,
    /// `WN_FILTER`: the decided-store epoch of the child's bucket when it was last read from the table
    seen: u32,
    key: u64,
    pn: u32,
    dn: u32,
}

impl<'a> Dfpn<'a> {
    pub fn new(tt: &'a Table, attacker: u8, o: ProveOpts) -> Dfpn<'a> {
        let width = o.attacker_width.min(254) as u8;
        let (ct, co, vt) = (o.capture_threats, o.capture_opens, o.vct_threats);
        if o.wide_node & WN_FILTER != 0 {
            tt.enable_decided_epochs();
        }
        Dfpn {
            tt: TableView::new(tt, attacker),
            attacker,
            o,
            width,
            limit: u64::MAX,
            stats: DfpnStats::default(),
            vcf: Vcf::with_bits(20_000, 20).with_capture_threats(ct).with_capture_opens(co),
            hid: Vcf::with_bits(3000, 18).with_capture_threats(ct).with_capture_opens(co),
            vct: {
                let mut v = Vct::with_bits(20_000, 18).with_options(ct, vt);
                v.capture_opens = co;
                v
            },
            win_hist: vec![0; SIZE * 64],
            root_depth: 0,
            stop: None,
            deadline: None,
            mcache: std::collections::HashMap::new(),
            use_mcache: true,
            smoves: None,
            engine: None,
            w: crate::eval::builtin_weights(),
            dbg: false,
            fmemo: Vec::new(),
            memo_bits: 20,
            memo_budget: true,
            giveup: (12, 3),
            rank: None,
            sim_last: None,
            sim_root: 0,
            sim_best: NOMOVE,
            repair_plain: false,
            zones: std::collections::HashMap::new(),
            tzones: std::collections::HashMap::new(),
            transfer_log: None,
            wcache: std::collections::HashMap::new(),
            tss: None,
            zfail_why: 0,
            rzs_seen: std::collections::HashSet::new(),
            zmiss_why: 0,
            zmiss_at: Vec::new(),
            tss5: None,
            tss_sub: None,
            tss_only: false,
            aux: None,
            mc_salt: 0,
            mc_ib: crate::ib::mc_salt(),
            hint_stone: None,
            soft_store: false,
            cmap: None,
            repair_nodes: 0,
            b14v: None,
        }
    }

    /// Entries in the move cache (diagnostics).
    pub fn mcache_len(&self) -> usize {
        self.mcache.len()
    }

    /// Diagnostics: empties the move cache (`mcache`) and/or the continuous-four solvers' failure tables (`vcf`),
    /// as a fresh searcher has them.
    pub fn clear_caches(&mut self, mcache: bool, vcf: bool) {
        if mcache {
            self.mcache.clear();
        }
        if vcf {
            self.vcf.clear_failed();
            self.hid.clear_failed();
        }
    }

    /// The move cache's key for `pos` (its key as it stands, salted while a replay runs with its own probe).
    #[inline]
    fn mc_key(&self, pos: &Position) -> u64 {
        pos.keys[0] ^ self.mc_salt ^ self.mc_ib
    }

    /// `mc_key` for tests (tests/ib_lattice.rs: the hygiene salt `ib::mc_salt` reaches the move cache's keys).
    #[doc(hidden)]
    pub fn move_cache_key(&self, pos: &Position) -> u64 {
        self.mc_key(pos)
    }

    /// Switches the continuous-four searches to node limit `probe` (0, or `probe_nodes` itself: no change) for a
    /// replay; returns what `end_probe` restores.
    fn begin_probe(&mut self, probe: u64) -> Option<(u64, u64)> {
        if probe == 0 || probe == self.o.probe_nodes {
            return None;
        }
        let saved = (self.o.probe_nodes, self.mc_salt);
        self.o.probe_nodes = probe;
        self.mc_salt = mix64(probe ^ 0x7265_706c_6179_5052);
        Some(saved)
    }
    fn end_probe(&mut self, saved: Option<(u64, u64)>) {
        if let Some((p, s)) = saved {
            self.o.probe_nodes = p;
            self.mc_salt = s;
        }
    }

    /// `ProveOpts::stone_hint` at an attacker node: the best move stored for this position without the defender
    /// stone `hint_stone` (the template: the AND node's pass position, played on as here), if the table holds it
    /// as proven and the move is legal here. Captures that involve the stone make the template another position,
    /// whose entry is then missing or unrelated: only the order of the attacker's moves can suffer.
    fn stone_hint_move(&self, pos: &Position) -> Option<u16> {
        let r = self.hint_stone? as usize;
        let def = 3 - self.attacker;
        if pos.board[r] != def {
            return None;
        }
        let t = tables();
        let base = def as usize * SIZE;
        let (mut bs, mut k) = (0usize, u64::MAX);
        for s in 0..8 {
            let ks = pos.keys[s] ^ t.z[base + t.sym[s][r] as usize];
            if ks < k {
                k = ks;
                bs = s;
            }
        }
        let e = self.tt.get(k).filter(|e| e.pn == 0 && e.best != NOMOVE)?;
        let m = t.sym[t.sym_inv[bs]][e.best as usize];
        (pos.board[m as usize] == EMPTY && pos.is_legal(m as usize)).then_some(m)
    }

    /// A real cell's counterpart in the template of the replay in progress (`NOCELL` off the template's board).
    #[inline]
    fn to_tpl(&self, c: u16) -> u16 {
        match &self.cmap {
            None => c,
            Some(m) => m.fwd[c as usize],
        }
    }
    /// A template cell's counterpart in the real position (`NOCELL` off the real board).
    #[inline]
    fn to_real(&self, c: u16) -> u16 {
        match &self.cmap {
            None => c,
            Some(m) => m.inv[c as usize],
        }
    }
    /// What the template has on real cell `c`'s counterpart (`OFF` where it has none).
    #[inline]
    fn tpl_cell(&self, pt: &Position, c: usize) -> u8 {
        let t = self.to_tpl(c as u16);
        if t == crate::twin::NOCELL { OFF } else { pt.board[t as usize] }
    }

    pub fn attacker(&self) -> u8 {
        self.attacker
    }
    /// `pos`'s key in the shared table for this search (salted with the attacker)
    pub fn table_key(&self, pos: &Position) -> u64 {
        table_key(pos, self.attacker)
    }
    /// `pos`'s table entry for this search's attacker (of any width)
    pub fn entry(&self, pos: &Position) -> Option<Entry> {
        self.tt.get(pos.tkey())
    }
    /// Whether replays take `LOADED` proofs as templates (`ProveOpts::loaded_hints`): never with proof transfer,
    /// which reads the template's tree to build a zone, and a `LOADED` proof has no complete tree.
    pub fn loaded_hints(&self) -> bool {
        self.o.loaded_hints && self.o.zone_transfer == 0
    }
    /// Whether a table entry can be a replay template (its best moves read as the template's proof): a proof, not
    /// one made by transfer (no tree of its own), and a `LOADED` one only with `loaded_hints`.
    pub fn template_ok(&self, e: &Entry) -> bool {
        e.pn == 0 && e.width != TRANSFERRED && (e.width != LOADED || self.loaded_hints())
    }

    /// The table's numbers for a position (by `canon_key`), if they apply to this search's width.
    fn look(&self, key: u64) -> Option<(u32, u32)> {
        if let Some(a) = &self.aux {
            // a pre-check sub-search: proofs and universal results from the shared entries, its own numbers from
            // its own (salted) entries
            if let Some(e) = self.tt.get(key).filter(|e| e.pn == 0 || e.width == ANYW) {
                return Some((e.pn, e.dn));
            }
            let e = a.get(key)?;
            return if e.width == self.width { Some((e.pn, e.dn)) } else { None };
        }
        let e = self.tt.get(key)?;
        if e.pn == 0 || e.width == ANYW || e.width == self.width {
            Some((e.pn, e.dn))
        } else {
            None
        }
    }
    fn put(&self, pos: &Position, pn: u32, dn: u32, best: u16, work: u64, universal: bool) {
        let width = if pn == 0 || universal { ANYW } else { self.width };
        if crate::ib::get().census {
            crate::ib::census(pos, pos.tkey());
        }
        let e = Entry { pn, dn, best: canon_move(pos, best), width, work: work.min(u32::MAX as u64) as u32 };
        match &self.aux {
            // a pre-check sub-search keeps its open entries and width-bound disproofs apart, so they never replace
            // the main search's numbers for the same position
            Some(a) if width != ANYW => a.put(pos.tkey(), e),
            _ if self.soft_store => self.tt.put_soft(pos.tkey(), e),
            _ => self.tt.put(pos.tkey(), e),
        }
    }

    /// Some(true): the attacker wins here; Some(false): the defender does (or depth limit); None: search.
    fn terminal(&mut self, pos: &mut Position, depth: usize) -> Option<bool> {
        let t0 = std::time::Instant::now();
        let r = self.terminal_inner(pos, depth);
        self.stats.ms[0] += t0.elapsed().as_micros() as u64;
        r
    }

    fn terminal_inner(&mut self, pos: &mut Position, depth: usize) -> Option<bool> {
        let att = self.attacker;
        let me = pos.to_move;
        let or = me == att;
        if pos.winner != 0 {
            return Some(pos.winner == att);
        }
        if let Some(e) = self.tt.get(pos.tkey()) {
            if e.pn == 0 {
                return Some(true);
            }
            if e.dn == 0 && e.width == ANYW {
                return Some(false);
            }
        }
        if pos.winning_move(me).is_some() {
            return Some(or);
        }
        if depth >= self.o.max_depth as usize {
            return Some(false);
        }
        // a position whose move list is cached was found not terminal before: skip the continuous-four search
        let mk = self.mc_key(pos);
        if self.use_mcache && (self.mcache.contains_key(&mk) || self.smoves.is_some_and(|m| m.contains(mk))) {
            return None;
        }
        // the defender's own continuous fours only give disproofs (they prune attacker moves): a smaller budget
        self.vcf.limit = if or { self.o.probe_nodes } else { self.o.probe_nodes / self.o.def_vcf_div.max(1) };
        self.vcf.kind(if or { QK_TERM_OR } else { QK_TERM_AND });
        if self.vcf.solve(pos, self.o.vcf_depth).is_some() {
            if or {
                self.stats.vcf_wins += 1;
                self.stats.vcf_ct_wins += (self.vcf.last_ct > 0) as u64;
            }
            if or { self.put(pos, 0, INF, NOMOVE, 1, true) } else { self.put(pos, INF, 0, NOMOVE, 1, true) }
            return Some(or);
        }
        if depth >= self.o.max_depth as usize {
            return Some(false);
        }
        if or && self.o.gomoku & 1 != 0 && !self.o.no_zone && self.gomoku_win(pos) {
            self.put(pos, 0, INF, NOMOVE, 1, true);
            return Some(true);
        }
        None
    }

    fn tss(&mut self) -> &mut crate::gomoku::Tss {
        let (n, bits) = (self.o.gomoku_nodes, 18);
        self.tss.get_or_insert_with(|| Box::new(crate::gomoku::Tss::new(n, bits)))
    }

    /// Gomoku mode at an attacker node (attacker to move): the cheap gate, then the threat-space search.
    fn gomoku_win(&mut self, pos: &mut Position) -> bool {
        use crate::gomoku::*;
        let att = self.attacker;
        count(K_ATT, 1);
        if capture_free(pos) {
            count(K_NOCAP, 1);
        }
        let local = self.o.gomoku & 4 != 0;
        match gate(pos, att, local) {
            0 => {}
            1 => {
                count(K_GCAP, 1);
                return false;
            }
            _ => {
                count(K_GFOUR, 1);
                return false;
            }
        }
        count(K_GATE, 1);
        // held only because local mode allows defender captures on the board
        let lonly = local && pos.find_capture(3 - att).is_some();
        count(K_LGATE, lonly as u64);
        if pos.kc[3 - att as usize][3] > 0 {
            count(K_GTHREE, 1);
        }
        let t0 = std::time::Instant::now();
        let (nodes, depth) = (self.o.gomoku_nodes, self.o.gomoku_depth);
        let tss = self.tss();
        tss.limit = nodes;
        tss.local = local;
        let r = tss.solve(pos, depth);
        let (n, three, risky) = (tss.nodes, tss.last_three, tss.risky);
        count(K_NODES, n);
        count(K_US, t0.elapsed().as_micros() as u64);
        if r {
            count(K_WIN, 1);
            count(K_WIN3, three as u64);
            count(K_LWIN, (lonly || risky > 0) as u64);
            count(K_RISKY, risky);
            self.tt.table.mark_uncertified(PROOFS_GOMOKU);
        }
        r
    }

    /// Gomoku mode at a quiet defender node, `pos` flipped (the attacker to move after a defender pass): the
    /// threat-space win's relevance zone, if one is found.
    fn gomoku_zone(&mut self, pos: &mut Position) -> Option<Vec<u16>> {
        use crate::gomoku::*;
        count(K_DEF, 1);
        if gate(pos, self.attacker, false) != 0 {
            return None;
        }
        count(K_DEFGATE, 1);
        let t0 = std::time::Instant::now();
        let (nodes, depth) = (self.o.gomoku_nodes, self.o.gomoku_depth);
        let tss = self.tss();
        tss.limit = nodes;
        // zones are strict: a defender move off the zone could add a capture that the local rules count on
        tss.local = false;
        let z = tss.solve_zone(pos, depth);
        count(K_DNODES, tss.nodes);
        count(K_DUS, t0.elapsed().as_micros() as u64);
        if z.is_some() {
            count(K_DEFWIN, 1);
            self.tt.table.mark_uncertified(PROOFS_GOMOKU);
        }
        z
    }

    /// Moves of a non-terminal node with initial weights, and whether this is a quiet (full-width) defender node.
    fn gen_moves(&mut self, pos: &mut Position, depth: usize) -> (Vec<(u16, u32)>, bool) {
        debug_assert_eq!(self.mc_ib, crate::ib::mc_salt(), "a Dfpn used outside the board-mode stretch it was made in (or the other way)");
        if !self.use_mcache || depth == self.root_depth {
            return self.gen_moves_raw(pos, depth);
        }
        // keyed by the position as it stands, not its canonical form: the threat solvers break ties by cell, so
        // a mirrored position may find the mirror-image line, and a replay needs the list this orientation gives
        let key = self.mc_key(pos);
        if let Some((ms, full)) = self.mcache.get(&key) {
            self.stats.mcache_hits += 1;
            return (ms.clone(), *full);
        }
        // another worker's list (`--par-moves`)
        let shared = self.smoves.and_then(|m| m.get(key));
        let (ms, full) = match &shared {
            Some(e) => (e.0.clone(), e.1),
            None => self.gen_moves_raw(pos, depth),
        };
        if self.mcache.len() >= 1 << 19 {
            self.mcache.clear();
        }
        self.mcache.insert(key, (ms.clone(), full));
        if let (Some(m), None) = (self.smoves, &shared) {
            m.put(key, &ms, full);
        }
        (ms, full)
    }

    fn gen_moves_raw(&mut self, pos: &mut Position, depth: usize) -> (Vec<(u16, u32)>, bool) {
        let t0 = std::time::Instant::now();
        let or = pos.to_move == self.attacker;
        let mut r = self.gen_moves_inner(pos, depth);
        // the defender list's kind (`ib_filter`): forced (a four or a capture win to answer), zone, quiet; only
        // classified when the infinite-board mode is on (its profile and `--near-quiet` read it)
        let ibo = crate::ib::get();
        if ibo.active() {
            let kind = if or {
                0
            } else if r.1 {
                2
            } else if pos.n4(self.attacker) > 0 || self.capture_win_threat(pos, self.attacker) {
                0
            } else {
                1
            };
            ib_filter(pos, or, kind, depth.saturating_sub(self.root_depth), &mut r.0, &mut self.stats);
        }
        self.stats.ms[if or { 1 } else { 2 }] += t0.elapsed().as_micros() as u64;
        r
    }

    /// `dfpn-tree --box-check W` (A9's check): the defender's replies at `pos` as the jobs list them (one per
    /// symmetry class), filtered with the process's infinite-board options but with no box (`without`) and with
    /// the box `w` on Player 2 only (`with`, as `--box w --box-p2`), and the list's kind (0 forced, 1 zone, 2 quiet).
    pub fn box_lists(&mut self, pos: &mut Position, w: i32) -> (Vec<u16>, Vec<u16>, usize) {
        let (raw, full) = self.gen_moves_inner(pos, 0);
        let or = pos.to_move == self.attacker;
        let kind = if or {
            0
        } else if full {
            2
        } else if pos.n4(self.attacker) > 0 || self.capture_win_threat(pos, self.attacker) {
            0
        } else {
            1
        };
        let o = crate::ib::get();
        let mut without = raw.clone();
        ib_filter_with(crate::ib::IbOpts { box_w: 0, ..o }, pos, or, kind, 0, &mut without, &mut self.stats);
        let mut with = raw;
        ib_filter_with(crate::ib::IbOpts { box_w: w, box_p2: true, ..o }, pos, or, kind, 0, &mut with, &mut self.stats);
        (without.into_iter().map(|x| x.0).collect(), with.into_iter().map(|x| x.0).collect(), kind)
    }

    /// At an attacker node: if the defender wins by continuous fours when the attacker passes, the cells that win
    /// depended on plus the attacker's global counters (its fours, captures and capture threats), sorted; the only
    /// moves that can stop it. None: no such win found within the probe's budget.
    fn defender_win_zone(&mut self, pos: &mut Position) -> Option<Vec<u16>> {
        let att = pos.to_move;
        flip_side(pos);
        self.vcf.limit = if self.o.must_defend_nodes > 0 { self.o.must_defend_nodes } else { self.o.probe_nodes };
        self.vcf.kind(QK_MUSTDEF);
        let z = self.vcf.solve_zone(pos, self.o.vcf_depth).map(|_| self.vcf.zone().clone());
        flip_side(pos);
        let mut z = z?;
        global_counters(pos, att, &mut z);
        z.sort_unstable();
        z.dedup();
        Some(z)
    }

    /// At an attacker node reached by a defender move: the stored best move of the parent position with that
    /// move replaced by a pass (the pass proof the parent replays), if that is proven.
    fn pass_template_move(&self, pos: &mut Position) -> Option<u16> {
        if pos.move_count == 0 {
            return None;
        }
        let last = pos.hist[pos.move_count - 1] as usize;
        // reached by a pass (the stone on the last cell is the attacker's own) or the root: no template
        if pos.board[last] != 3 - self.attacker {
            return None;
        }
        pos.undo();
        flip_side(pos);
        let e = self.tt.get(pos.tkey());
        let b = e.filter(|e| e.pn == 0).map(|e| actual_move(pos, e.best));
        flip_side(pos);
        pos.make(last);
        b.filter(|&b| b != NOMOVE && pos.board[b as usize] == EMPTY)
    }

    /// With capture threats: p is one capture from a capture win and has a capture on the board, which forces the
    /// side to move like a four. Its only answers are p's capture cells and its own captures (its own wins at once
    /// were found by `terminal`; `threat::threat_answers`): any other move leaves the capture, which wins. Not under
    /// `no_zone`, so that the zone-free checker keeps its full-width lists.
    fn capture_win_threat(&self, pos: &Position, p: u8) -> bool {
        self.o.capture_threats && !self.o.no_zone && pos.captures[p as usize] >= 4 && pos.find_capture(p).is_some()
    }

    fn gen_moves_inner(&mut self, pos: &mut Position, depth: usize) -> (Vec<(u16, u32)>, bool) {
        #[cfg(feature = "labels")]
        labels::scratch_begin(pos.keys[0]);
        let att = self.attacker;
        let me = pos.to_move;
        let or = me == att;
        let t = tables();
        let stab = pos.stabilizer();
        let mut moves: Vec<(u16, u32)> = Vec::new();
        // `bb-opt`: the cells already listed as a bit set (the same test as the scan of the list, without the
        // quadratic cost on full-width lists)
        #[cfg(feature = "bb-opt")]
        let listed: [std::cell::Cell<u64>; SIZE.div_ceil(64)] = Default::default();
        let push_unique = |moves: &mut Vec<(u16, u32)>, c: usize, w: u32| {
            if stab.len() == 1 {
                #[cfg(feature = "bb-opt")]
                {
                    let (s, b) = (&listed[c >> 6], 1u64 << (c & 63));
                    if s.get() & b == 0 {
                        s.set(s.get() | b);
                        moves.push((c as u16, w));
                    }
                }
                #[cfg(not(feature = "bb-opt"))]
                if !moves.iter().any(|&(m, _)| m as usize == c) {
                    moves.push((c as u16, w));
                }
                return;
            }
            let rep = stab.iter().map(|&s| t.sym[s][c]).min().unwrap();
            if !moves.iter().any(|&(m, _)| stab.iter().map(|&s| t.sym[s][m as usize]).min().unwrap() == rep) {
                moves.push((c as u16, w));
            }
        };
        let opp = 3 - me;
        let mut full = false;
        let capture_win = pos.n4(opp) == 0 && self.capture_win_threat(pos, opp);
        if pos.n4(opp) > 0 || capture_win {
            self.stats.forced_nodes += 1;
            self.stats.capture_forced += capture_win as u64;
            #[cfg(feature = "labels")]
            labels::scratch_kind(b'F');
            let mut v = Vec::new();
            if capture_win {
                threat_answers(pos, true, &mut v);
            } else {
                pos.five_cells(opp, &mut v);
                pos.capture_moves(me, &mut v);
            }
            for c in v {
                if pos.is_legal(c as usize) {
                    push_unique(&mut moves, c as usize, 1);
                }
            }
        } else if or && self.tss_only {
            // pre-check sub-search: the threat-space search's winning first moves only
            for c in self.tss_moves(pos, self.o.tss_first, None) {
                if pos.is_legal(c as usize) {
                    push_unique(&mut moves, c as usize, 1);
                }
            }
        } else if or && depth == self.root_depth && !self.o.root_moves.is_empty() {
            #[cfg(feature = "labels")]
            labels::scratch_kind(b'R');
            let rm = self.o.root_moves.clone();
            for (rank, &c) in rm.iter().take(self.o.attacker_width).enumerate() {
                if pos.is_legal(c as usize) {
                    push_unique(&mut moves, c as usize, 1 + rank as u32 / 3);
                }
            }
        } else if or {
            // threat-space pre-check: a found line proven by the sub-search is this node's only move (proven in
            // the table, so the node is proven at once); else its first move may go first
            let mut tss_first: Option<u16> = None;
            if self.o.tss != 0 && self.o.tss & 4 == 0 {
                match self.tss_precheck(pos, depth, None) {
                    (Some(m), _) => {
                        push_unique(&mut moves, m as usize, 1);
                        return (moves, false);
                    }
                    (None, f) => tss_first = f.filter(|_| self.o.tss & 2 != 0),
                }
            }
            // must defend: when the defender wins by continuous fours if the attacker passes, every other move
            // loses at once, so only that win's zone and the attacker's global counters are candidates
            let allowed: Option<Vec<u16>> = if self.o.must_defend { self.defender_win_zone(pos) } else { None };
            if allowed.is_some() {
                self.stats.must_defend += 1;
            }
            #[cfg(feature = "labels")]
            labels::scratch_kind(if allowed.is_some() { b'M' } else { b'N' });
            let ok = |c: usize| allowed.as_ref().is_none_or(|z| z.binary_search(&(c as u16)).is_ok());
            // `stone_hint`: the template's best move, put first (only the order changes)
            let hint = if self.hint_stone.is_some() { self.stone_hint_move(pos).filter(|&h| ok(h as usize)) } else { None };
            let mut cands: Vec<(usize, f64)> = Vec::new();
            for &c in &t.onboard {
                let c = c as usize;
                let restrict = pos.move_count == 2 && pos.tournament;
                let near = if restrict { pos.near[2][c] } else { pos.near[1][c] };
                // the zone's cells are candidates however far they are
                if !pos.is_legal(c) || !ok(c) || (near == 0 && pos.move_count > 1 && allowed.is_none()) {
                    continue;
                }
                cands.push((c, move_score(pos, c, me)));
            }
            // stable sort over cells in board order: ties go to the lower cell, so the list depends on the
            // position alone
            cands.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
            // tactical moves kept outside the width (keep_tactical bits): the move that proved the pass at the
            // parent defender node, captures, saving a pair the defender could capture next (playing the capture
            // cell)
            let mut keep: Vec<usize> = Vec::new();
            let kt = self.o.keep_tactical;
            if kt != 0 {
                let mut v: Vec<u16> = Vec::new();
                if kt & 4 != 0 {
                    if let Some(b) = self.pass_template_move(pos) {
                        v.push(b);
                    }
                }
                if kt & 1 != 0 {
                    pos.capture_moves(me, &mut v);
                }
                if kt & 2 != 0 {
                    pos.capture_moves(3 - me, &mut v);
                }
                for c in v {
                    let c = c as usize;
                    if pos.is_legal(c) && ok(c) && !keep.contains(&c) {
                        keep.push(c);
                    }
                }
            }
            if depth - self.root_depth < self.o.engine_plies {
                // near the root: rank by a short engine search (value for the defender after the move, lowest first)
                cands.truncate(self.o.attacker_width * 3);
                #[cfg(feature = "labels")]
                labels::scratch_kind(b'E');
                let en = self.engine.get_or_insert_with(|| Box::new(crate::search::Searcher::new(18)));
                let mut ranked: Vec<(usize, i32)> = Vec::new();
                for &(c, _) in &cands {
                    pos.make(c);
                    let v = if pos.winner != 0 { -1_000_000_000 } else { en.probe(pos, 6, self.o.engine_nodes, 10).0 };
                    pos.undo();
                    ranked.push((c, v));
                }
                ranked.sort_by_key(|x| x.1);
                let nr = ranked.len().min(self.o.attacker_width);
                for (rank, (c, _)) in ranked.into_iter().take(self.o.attacker_width).enumerate() {
                    push_unique(&mut moves, c, 1 + rank as u32 / 2);
                }
                let n0 = moves.len();
                for &c in &keep {
                    push_unique(&mut moves, c, 1 + nr as u32 / 2);
                }
                self.stats.kept += (moves.len() - n0) as u64;
                if let Some(h) = hint {
                    self.stats.stone_hints += 1;
                    put_first(&mut moves, h, &stab);
                }
                return (moves, false);
            }
            cands.truncate(self.o.attacker_width * 2);
            // near the root: reorder those candidates by playout win rates (an attacker restriction: sound)
            if let Some(r) = self.rank.as_mut().filter(|r| depth - self.root_depth < r.plies) {
                r.reorder(pos, &mut cands, self.o.attacker_width, self.stop, self.deadline);
            }
            let hc = if self.o.hidden_cands == 0 { cands.len() } else { self.o.hidden_cands };
            let mut scored: Vec<(usize, u32)> = Vec::new();
            let mut threats: Vec<u16> = Vec::new();
            for (rank, &(c, _)) in cands.iter().enumerate() {
                if rank >= hc {
                    #[cfg(feature = "labels")]
                    labels::note(c, rank, 0, 0);
                    scored.push((c, 2 + rank as u32 / 3));
                    continue;
                }
                // feature `bitboard`: the continuous-four solver reads only what `make_bb` keeps
                #[cfg(feature = "bitboard")]
                pos.make_bb(c);
                #[cfg(not(feature = "bitboard"))]
                pos.make(c);
                let hidden = if pos.winner != 0 {
                    true
                } else {
                    flip_side(pos);
                    self.hid.limit = self.o.hidden_nodes;
                    self.hid.kind(QK_HIDDEN);
                    let h = self.hid.solve(pos, 8).is_some();
                    flip_side(pos);
                    h
                };
                #[cfg(feature = "bitboard")]
                pos.undo_bb();
                #[cfg(not(feature = "bitboard"))]
                pos.undo();
                if hidden {
                    threats.push(c as u16);
                }
                #[cfg(feature = "labels")]
                labels::note(c, rank, if hidden { labels::F_CHECKED | labels::F_HIDDEN } else { labels::F_CHECKED }, 0);
                scored.push((c, if hidden { 1 } else { 2 + rank as u32 / 3 }));
            }
            if self.o.tss & 4 != 0 && !threats.is_empty() {
                // gated pre-check: the threat-space search from the moves that threaten continuous fours only
                match self.tss_precheck(pos, depth, Some(&threats)) {
                    (Some(m), _) => {
                        let mut moves = Vec::new();
                        push_unique(&mut moves, m as usize, 1);
                        return (moves, false);
                    }
                    (None, f) => tss_first = f.filter(|_| self.o.tss & 2 != 0),
                }
            }
            let d = depth.min(63);
            let wh = &self.win_hist[d * SIZE..d * SIZE + SIZE];
            let mut extra: Vec<usize> = (0..SIZE).filter(|&c| wh[c] > 0 && pos.is_legal(c) && ok(c)).collect();
            extra.sort_by_key(|&c| std::cmp::Reverse(wh[c]));
            for &c in extra.iter().take(3) {
                #[cfg(feature = "labels")]
                labels::note(c, 255, labels::F_HIST, wh[c]);
                if let Some(e) = scored.iter_mut().find(|x| x.0 == c) {
                    e.1 = e.1.min(1);
                } else {
                    scored.push((c, 1));
                }
            }
            scored.sort_by_key(|x| x.1);
            let last_w = scored.get(self.o.attacker_width.saturating_sub(1)).map_or(2, |x| x.1);
            let mut rest: Vec<(usize, u32)> = Vec::new();
            for (k, (c, w)) in scored.into_iter().enumerate() {
                if k < self.o.attacker_width {
                    push_unique(&mut moves, c, w);
                } else if keep.contains(&c) {
                    rest.push((c, w));
                }
            }
            // kept moves past the width, in rank order, then those outside the ranked candidates
            for &c in &keep {
                if !rest.iter().any(|x| x.0 == c) {
                    rest.push((c, last_w + 1));
                }
            }
            let n0 = moves.len();
            for (c, w) in rest {
                push_unique(&mut moves, c, w.max(last_w));
            }
            self.stats.kept += (moves.len() - n0) as u64;
            if let Some(f) = tss_first.filter(|&f| ok(f as usize)) {
                self.stats.tss_first += 1;
                match moves.iter().position(|x| x.0 == f) {
                    Some(k) => {
                        let mut e = moves.remove(k);
                        e.1 = 1;
                        moves.insert(0, e);
                    }
                    None => moves.insert(0, (f, 1)),
                }
            }
            if let Some(h) = hint {
                self.stats.stone_hints += 1;
                put_first(&mut moves, h, &stab);
            }
        } else {
            // `no_zone`: every quiet defender node is searched full width (an independent checker)
            flip_side(pos);
            self.vcf.limit = self.o.probe_nodes;
            self.vcf.kind(QK_PASS);
            let mut zone: Option<Vec<u16>> =
                if self.o.no_zone { None } else { self.vcf.solve_zone(pos, self.o.vcf_depth).map(|_| self.vcf.zone().clone()) };
            if zone.is_some() && self.vcf.last_ct > 0 {
                self.stats.zone_ct += 1;
            }
            // B14: the list narrowed to the intersection of more wins' zones (a VCF zone only, not a VCT one); the
            // cells it dropped, for the counters
            let mut b14_dropped: Option<Vec<u16>> = None;
            if self.o.b14 > 0 {
                if let Some(z) = zone.as_mut() {
                    b14_dropped = Some(self.b14_narrow(pos, z));
                }
            }
            let mut gz = false;
            if zone.is_none() && self.o.gomoku & 2 != 0 && !self.o.no_zone && !self.o.threat_mode {
                zone = self.gomoku_zone(pos);
                gz = zone.is_some();
            }
            if zone.is_none() && self.o.threat_mode && !self.o.no_zone {
                self.vct.limit = self.o.probe_nodes;
                if let Some(z) = self.vct.solve_zone(pos, self.o.vct_depth) {
                    // a defender list from a VCT zone (not certified): every proof above it is marked
                    self.tt.table.mark_uncertified(PROOFS_VCT_ZONES);
                    zone = Some(z);
                }
            }
            flip_side(pos);
            match zone {
                Some(mut z) => {
                    self.stats.zone_nodes += 1;
                    global_counters(pos, me, &mut z);
                    z.sort_unstable();
                    z.dedup();
                    for &c in &z {
                        if pos.board[c as usize] == EMPTY && pos.is_legal(c as usize) {
                            push_unique(&mut moves, c as usize, 1);
                        }
                    }
                    if gz {
                        crate::gomoku::count(crate::gomoku::K_ZCELLS, moves.len() as u64);
                    }
                    if let Some(d) = b14_dropped {
                        // list sizes: as listed, and with the dropped cells the counters do not hold back
                        let after = moves.len() as u64;
                        let back = d.iter().filter(|&&c| z.binary_search(&c).is_err() && pos.is_legal(c as usize)).count() as u64;
                        B14[4].fetch_add((back > 0) as u64, Relaxed);
                        B14[5].fetch_add(after + back, Relaxed);
                        B14[6].fetch_add(after, Relaxed);
                        B14[8].fetch_add((after == 0) as u64, Relaxed);
                    }
                }
                None => {
                    full = true;
                    self.stats.full_width += 1;
                    for &c in &t.onboard {
                        if pos.is_legal(c as usize) {
                            push_unique(&mut moves, c as usize, 1);
                        }
                    }
                }
            }
        }
        (moves, full)
    }

    /// The threat-space search's winning first moves at an attacker node (at most `max`).
    fn tss_moves(&mut self, pos: &mut Position, max: usize, roots: Option<&[u16]>) -> Vec<u16> {
        let o = &self.o;
        let ts = self.tss5.get_or_insert_with(|| Box::new(crate::tss::Tss::new(18)));
        ts.limit = o.tss_nodes;
        ts.max_depth = o.tss_depth;
        ts.width = o.tss_width;
        ts.counter = o.tss_counter;
        ts.dep_all = o.tss & 8 != 0;
        let t0 = std::time::Instant::now();
        let r = match roots {
            Some(r) => ts.solve_from(pos, r, max),
            None => ts.solve(pos, max),
        };
        self.stats.tss_us += t0.elapsed().as_micros() as u64;
        self.stats.tss_calls += 1;
        self.stats.tss_nodes += ts.nodes;
        self.stats.tss_found += !r.is_empty() as u64;
        r
    }

    /// The pre-check at a quiet attacker node: a threat-space line, proven by the sub-search when `tss` has bit 1.
    /// (the proven move, the line's first move)
    fn tss_precheck(&mut self, pos: &mut Position, depth: usize, roots: Option<&[u16]>) -> (Option<u16>, Option<u16>) {
        let firsts = self.tss_moves(pos, self.o.tss_first, roots);
        if firsts.is_empty() {
            return (None, None);
        }
        if self.o.tss & 1 == 0 || self.o.tss_verify == 0 {
            return (None, Some(firsts[0]));
        }
        if self.tss_sub.is_none() {
            let mut sub = Dfpn::new(self.tt.table, self.attacker, self.o.clone());
            sub.tss_only = true;
            sub.width = TSS_WIDTH;
            sub.aux = Some(TableView { table: self.tt.table, salt: attacker_salt(self.attacker) ^ TSS_SALT });
            sub.use_mcache = self.use_mcache;
            sub.memo_bits = self.memo_bits;
            sub.memo_budget = self.memo_budget;
            sub.giveup = self.giveup;
            self.tss_sub = Some(Box::new(sub));
        }
        let sub = self.tss_sub.as_mut().unwrap();
        sub.stop = self.stop;
        sub.deadline = self.deadline;
        sub.root_depth = depth;
        let c0 = sub.stats.mid_calls;
        let (us0, n0, k0) = (sub.stats.tss_us, sub.stats.tss_nodes, sub.stats.tss_calls);
        let t0 = std::time::Instant::now();
        sub.limit = c0 + self.o.tss_verify;
        let mut proven = None;
        for &m in &firsts {
            if !pos.is_legal(m as usize) {
                continue;
            }
            pos.make(m as usize);
            let (pn, _) = sub.mid(pos, INF - 1, INF - 1, depth + 1);
            pos.undo();
            if pn == 0 {
                proven = Some(m);
                break;
            }
            if sub.out_of_budget() {
                break;
            }
        }
        let used = sub.stats.mid_calls - c0;
        self.stats.tss_sub_us += t0.elapsed().as_micros() as u64;
        self.stats.tss_us += sub.stats.tss_us - us0;
        self.stats.tss_nodes += sub.stats.tss_nodes - n0;
        self.stats.tss_calls += sub.stats.tss_calls - k0;
        self.stats.mid_calls += used;
        self.stats.tss_mids += used;
        self.stats.tss_tries += 1;
        self.stats.tss_proven += proven.is_some() as u64;
        (proven, Some(firsts[0]))
    }

    /// B14 at a zone node: `pos` is the pass position (the attacker to move after the defender's pass), `z` the
    /// zone of the win `self.vcf` just found there. Up to `o.b14` more searches for a win, each with the
    /// attacker's forcing moves kept off the empty cells of the current intersection and the attacker cells of
    /// every win found so far (after a failure: the attacker cells only); each win found narrows the
    /// intersection to its own zone. `z` becomes the intersection's empty cells (the caller adds the global
    /// counters, as for one zone); returns the empty cells of `z` it dropped. Sound by the zone lemma: a defender
    /// move outside the result and the counters is outside some win's zone and the counters, and that win, an
    /// ordinary continuous-four proof, still works.
    fn b14_narrow(&mut self, pos: &mut Position, z: &mut Vec<u16>) -> Vec<u16> {
        let t0 = std::time::Instant::now();
        let set = |a: &mut [u64; 10], c: usize| a[c >> 6] |= 1 << (c & 63);
        let has = |a: &[u64; 10], c: usize| (a[c >> 6] >> (c & 63)) & 1 != 0;
        let mut inter = [0u64; 10];
        for &c in z.iter() {
            if pos.board[c as usize] == EMPTY {
                set(&mut inter, c as usize);
            }
        }
        let first = inter;
        let mut att = [0u64; 10];
        for &c in &self.vcf.zone_att {
            set(&mut att, c as usize);
        }
        let limit = if self.o.b14_nodes > 0 { self.o.b14_nodes } else { self.o.probe_nodes };
        let (ct, co) = (self.o.capture_threats, self.o.capture_opens);
        let v = self.b14v.get_or_insert_with(|| Box::new(Vcf::with_bits(limit, 18).with_capture_threats(ct).with_capture_opens(co)));
        v.limit = limit;
        let (mut tries, mut found, mut vnodes) = (0u64, 0u64, 0u64);
        let mut strong = true;
        for _ in 0..self.o.b14 {
            if inter.iter().all(|&w| w == 0) {
                break;
            }
            let mut forbid = att;
            if strong {
                for k in 0..10 {
                    forbid[k] |= inter[k];
                }
            }
            let mut salt = 0x9e37_79b9_7f4a_7c15u64;
            for &w in &forbid {
                salt = mix64(salt ^ w);
            }
            tries += 1;
            v.kind(QK_B14);
            let r = v.solve_zone_avoiding(pos, self.o.vcf_depth, &forbid, salt | 1);
            vnodes += v.nodes;
            if r.is_some() {
                found += 1;
                let mut zk = [0u64; 10];
                for &c in v.zone() {
                    set(&mut zk, c as usize);
                }
                for k in 0..10 {
                    inter[k] &= zk[k];
                }
                for &c in &v.zone_att {
                    set(&mut att, c as usize);
                }
            } else if strong {
                strong = false;
            } else {
                break;
            }
        }
        let mut dropped = Vec::new();
        if inter != first {
            z.retain(|&c| {
                let c = c as usize;
                if pos.board[c] != EMPTY || has(&inter, c) {
                    return true;
                }
                if has(&first, c) {
                    dropped.push(c as u16);
                }
                false
            });
            dropped.sort_unstable();
            dropped.dedup();
        }
        let b = &B14;
        b[0].fetch_add(1, Relaxed);
        b[1].fetch_add(tries, Relaxed);
        b[2].fetch_add(found, Relaxed);
        b[3].fetch_add((found > 0) as u64, Relaxed);
        b[7].fetch_add(inter.iter().all(|&w| w == 0) as u64, Relaxed);
        b[9].fetch_add(vnodes, Relaxed);
        b[10].fetch_add(t0.elapsed().as_micros() as u64, Relaxed);
        dropped
    }

    fn out_of_budget(&self) -> bool {
        self.stats.mid_calls >= self.limit
            || self.stop.is_some_and(|s| s.load(Relaxed))
            || (self.stats.mid_calls & 63 == 0 && self.deadline.is_some_and(|d| std::time::Instant::now() >= d))
    }

    /// Solves `pos` (attacker given at construction). Some(true) proven, Some(false) disproven within the
    /// width, None: budget spent.
    pub fn solve(&mut self, pos: &mut Position) -> Option<bool> {
        self.root_depth = 0;
        let (pn, dn) = self.mid(pos, INF - 1, INF - 1, 0);
        if pn == 0 {
            Some(true)
        } else if dn == 0 {
            Some(false)
        } else {
            None
        }
    }

    /// Sets up the children `moves[ch.len()..to]` of `pos` at the end of `ch`: make, key, wins at once, table
    /// probe, undo. `WN_CACHE`: from the cache entry `ce` where it knows a child (a decided one needs no make and
    /// no probe, an open one a probe only). `WN_LIGHT`: light makes (the key, the wins at once and the probe read
    /// nothing a light make leaves stale; the evaluation of `eval_init` does, so not with it).
    fn setup_children(&mut self, pos: &mut Position, moves: &[(u16, u32)], to: usize, ch: &mut Vec<Child>, ce: Option<&WideEntry>, wide: bool) {
        let t0 = std::time::Instant::now();
        let att = self.attacker;
        let or = pos.to_move == att;
        let from = ch.len();
        // `bb-opt`: the children made with `make_bb` (line words, keys, board, stone list, captures), which keeps
        // all that the key (`tkey`: the Zobrist keys, or under `--lattice-sym` the stones, board, captures and side)
        // and the wins at once read; `WN_LIGHT` is then moot. An evaluation-based start reads the full position,
        // so not with it. The table is read in a second pass below, with nothing written in between, so the
        // numbers are the plain loop's. (A prefetch of each child's bucket as its key is made, and before the
        // re-probes, measured 5% slower on j10-J7: the probes' TLB misses dominate, docs/lab/baseline.md.)
        let fast = cfg!(feature = "bb-opt") && self.o.eval_init == 0;
        let light = !fast && self.o.wide_node & WN_LIGHT != 0 && self.o.eval_init == 0;
        let filt = self.o.wide_node & WN_FILTER != 0;
        for k in from..to {
            let (m, w) = moves[k];
            if let Some(e) = ce {
                match e.state[k] {
                    CS_PROVEN => {
                        self.stats.wn_cache_decided += 1;
                        ch.push(Child { mv: m, searched: false, fact: CS_NONE, seen: 0, key: e.keys[k], pn: 0, dn: INF });
                        continue;
                    }
                    CS_LOST => {
                        self.stats.wn_cache_decided += 1;
                        ch.push(Child { mv: m, searched: false, fact: CS_LOST, seen: 0, key: e.keys[k], pn: INF, dn: 0 });
                        continue;
                    }
                    CS_OPEN if self.o.eval_init == 0 => {
                        self.stats.wn_cache_open += 1;
                        let key = e.keys[k];
                        let seen = if filt { self.tt.epoch(key) } else { 0 };
                        let (pn, dn) = match self.look(key) {
                            Some(v) => v,
                            None if or => (w.max(1), 1),
                            None => (1, w),
                        };
                        ch.push(Child { mv: m, searched: false, fact: CS_NONE, seen, key, pn, dn });
                        continue;
                    }
                    _ => {}
                }
            }
            #[cfg(feature = "bb-opt")]
            if fast {
                pos.make_bb(m as usize);
                let key = pos.tkey();
                let seen = if filt { self.tt.epoch(key) } else { 0 };
                // (0, 0), which no decided child has: probed in the second pass
                let (fact, pn, dn) = if pos.winner != 0 {
                    if pos.winner == att { (CS_PROVEN, 0, INF) } else { (CS_LOST, INF, 0) }
                } else if pos.winning_move(pos.to_move).is_some() {
                    if pos.to_move == att { (CS_PROVEN, 0, INF) } else { (CS_LOST, INF, 0) }
                } else {
                    (CS_NONE, 0, 0)
                };
                pos.undo_bb();
                ch.push(Child { mv: m, searched: false, fact, seen, key, pn, dn });
                continue;
            }
            if light {
                pos.make_light(m as usize);
            } else {
                pos.make(m as usize);
            }
            let key = pos.tkey();
            let mut fact = CS_NONE;
            // `WN_FILTER`: the epoch before the read (a decided store after it moves it)
            let seen = if filt { self.tt.epoch(key) } else { 0 };
            let (pn, dn) = if pos.winner != 0 {
                if pos.winner == att {
                    fact = CS_PROVEN;
                    (0, INF)
                } else {
                    fact = CS_LOST;
                    (INF, 0)
                }
            } else if pos.winning_move(pos.to_move).is_some() {
                if pos.to_move == att {
                    fact = CS_PROVEN;
                    (0, INF)
                } else {
                    fact = CS_LOST;
                    (INF, 0)
                }
            } else if let Some(v) = self.look(key) {
                v
            } else if self.o.eval_init > 0 {
                // the attacker's winning chance by the fitted evaluation (logistic, scale 300) sets how hard a proof
                // and a disproof look
                let e = crate::eval::evaluate(pos, &self.w) as f64;
                let q0 = 1.0 / (1.0 + (-e / 300.0).exp());
                let q = if pos.to_move == att { q0 } else { 1.0 - q0 }.clamp(0.02, 0.98);
                let cap = self.o.eval_init as f64;
                let pn = ((1.0 - q) / q).min(cap).max(1.0) as u32;
                let dn = (q / (1.0 - q)).min(cap).max(1.0) as u32;
                if or { (pn.max(w), dn) } else { (pn, dn.max(w)) }
            } else if or {
                (w.max(1), 1)
            } else {
                (1, w)
            };
            if light {
                pos.undo_light();
            } else {
                pos.undo();
            }
            ch.push(Child { mv: m, searched: false, fact, seen, key, pn, dn });
        }
        // `bb-opt`: the table probes of the children made above that are not decided (the cache's children never
        // have (0, 0))
        #[cfg(feature = "bb-opt")]
        if fast {
            for (c, &(_, w)) in ch[from..].iter_mut().zip(&moves[from..to]) {
                if c.pn == 0 && c.dn == 0 {
                    (c.pn, c.dn) = self.look(c.key).unwrap_or(if or { (w.max(1), 1) } else { (1, w) });
                }
            }
        }
        let ns = t0.elapsed().as_nanos() as u64;
        self.stats.ms[3] += ns / 1000;
        if !or {
            let n = (to - from) as u64;
            let decided = ch[from..].iter().filter(|c| c.pn == 0 || c.dn == 0).count() as u64;
            self.stats.wn_and_setup += n;
            self.stats.wn_and_decided += decided;
            self.stats.wn_and_setup_ns += ns;
            if wide {
                self.stats.wn_wide_setup += n;
                self.stats.wn_wide_decided += decided;
            }
        }
    }

    /// End of a frame at a wide defender node: counters, and `WN_CACHE` keeps what the frame knows of its children.
    fn wide_done(&mut self, ckey: u64, moves: &[(u16, u32)], ch: &[Child], ce: Option<WideEntry>, wide: bool) {
        if !wide {
            return;
        }
        self.stats.wn_lazy_saved += (moves.len() - ch.len()) as u64;
        if self.o.wide_node & WN_CACHE == 0 {
            return;
        }
        let n = moves.len();
        let mut e = ce.unwrap_or_else(|| WideEntry { mv: moves.iter().map(|x| x.0).collect(), keys: vec![0; n], state: vec![CS_NONE; n] });
        for (k, c) in ch.iter().enumerate() {
            e.keys[k] = c.key;
            // proofs and wins at once are facts; anything else (a disproof within the width, open) is probed again
            e.state[k] = if c.fact == CS_LOST || e.state[k] == CS_LOST {
                CS_LOST
            } else if c.pn == 0 {
                CS_PROVEN
            } else {
                CS_OPEN
            };
        }
        if self.wcache.len() >= WCACHE_MAX {
            self.wcache.clear();
        }
        self.wcache.insert(ckey, e);
    }

    fn mid(&mut self, pos: &mut Position, thpn: u32, thdn: u32, depth: usize) -> (u32, u32) {
        self.stats.mid_calls += 1;
        let calls0 = self.stats.mid_calls;
        if let Some(w) = self.terminal(pos, depth) {
            return if w { (0, INF) } else { (INF, 0) };
        }
        let att = self.attacker;
        let or = pos.to_move == att;
        let (moves, full) = self.gen_moves(pos, depth);
        if moves.is_empty() {
            // no relevant defender move: proven; an attacker without candidates: disproven within the width
            let r = if or { (INF, 0) } else { (0, INF) };
            self.put(pos, r.0, r.1, NOMOVE, 1, false);
            return r;
        }
        // lab (G1): record the list as first generated, apply the oracle's child (attacker nodes, never wide)
        #[cfg(feature = "labels")]
        let (moves, lab_force) = if or { self.lab_moves(pos, moves) } else { (moves, false) };
        // wide-node bookkeeping (`ProveOpts::wide_node`; every bit off: the search as before, plus counters)
        let wn = self.o.wide_node;
        let wide = !or && moves.len() >= WIDE_MIN;
        if or {
            self.stats.wn_or_entries += 1;
        } else {
            self.stats.wn_and_entries += 1;
            self.stats.wn_wide_entries += wide as u64;
        }
        // pass proof stage for quiet defender nodes
        let mut pass_pending = !or && full && self.o.pass_proofs;
        // `WN_CACHE`: this node's entry, out of the cache for the frame (a position never recurs below itself)
        let ckey = pos.keys[0];
        let mut ce: Option<WideEntry> = None;
        if wide && wn & WN_CACHE != 0 {
            match self.wcache.remove(&ckey) {
                Some(e) if e.mv.len() == moves.len() && e.mv.iter().zip(&moves).all(|(a, b)| *a == b.0) => {
                    self.stats.wn_cache_hits += 1;
                    ce = Some(e);
                }
                _ => self.stats.wn_cache_misses += 1,
            }
        }
        // `WN_LAZY`: a wide node's replies are set up after its pass stage, a chunk at a time; the rest,
        // moves[ch.len()..], is priced as one remainder child (so the node is never proven while it holds any)
        // `WN_DEFER` (and `WN_LAZY`): a wide node waiting on its pass proof sets up no child until the pass stage is
        // over (a frame that returns from the pass stage needs none)
        let lazy = wide && wn & WN_LAZY != 0;
        let defer = wide && pass_pending && wn & (WN_LAZY | WN_DEFER) != 0;
        let mut ch: Vec<Child> = Vec::with_capacity(moves.len());
        let first = if defer {
            0
        } else if lazy {
            LAZY_CHUNK.min(moves.len())
        } else {
            moves.len()
        };
        self.setup_children(pos, &moves, first, &mut ch, ce.as_ref(), wide);
        let pc = self.o.pass_cost;
        let mut pv: Option<(u32, u32)> = None;
        // progressive widening: an attacker node starts with its best `widen_step` moves and adds the next ones
        // only when all active moves are refuted (the list holds up to attacker_width moves)
        let step = self.o.widen_step;
        let mut active = if or && step > 0 { step.min(ch.len()) } else { ch.len() };
        // `WN_ROTATE`: where the next slice of re-reads starts; whether this frame counted a proven child outside
        // the active slice
        let mut rot = 0usize;
        let mut outside_seen = false;
        #[cfg(feature = "labels")]
        let mut lab_force = lab_force && step > 0 && ch.len() > 1;
        #[cfg(feature = "labels")]
        let lab_k = if lab_force { self.lab_key(pos) } else { 0 };
        #[cfg(feature = "labels")]
        if lab_force {
            active = 1;
            labels::forced_frame();
        }
        #[cfg(feature = "labels")]
        let mut lab_calls: Vec<u64> = if or && labels::dumping() { vec![0; ch.len()] } else { Vec::new() };
        loop {
            if pass_pending {
                flip_side(pos);
                let pk = pos.tkey();
                let loaded = self.tt.get(pk).is_some_and(|e| e.width == LOADED);
                let (ppn, pdn) = match self.look(pk) {
                    Some(v) if v.0 == 0 || v.1 == 0 => v,
                    _ => pv.unwrap_or_else(|| self.look(pk).unwrap_or((1, 1))),
                };
                if ppn == 0 && loaded && !self.loaded_hints() {
                    // proven in an earlier run: no tree to replay, search the replies (with `loaded_hints` its best
                    // moves are replayed as hints below: every step is re-checked, so holes only fail)
                    flip_side(pos);
                    pass_pending = false;
                    continue;
                }
                if ppn == 0 {
                    // replay the pass proof against every reply
                    self.stats.pass_proven += 1;
                    let mut tmpl = Box::new(pos.clone());
                    // the replay's identity for the failure memo: the template as it stands (replays read move
                    // lists in the orientation in front of them), its proof's first move, and the depth
                    let tbest = self.tt.get(pk).map_or(NOMOVE, |e| e.best);
                    let tkey = mix64(tmpl.keys[0] ^ mix64(((tbest as u64) << 32) | depth as u64));
                    flip_side(pos);
                    // `WN_LAZY`: the replays take every reply
                    if ch.len() < moves.len() {
                        self.setup_children(pos, &moves, moves.len(), &mut ch, ce.as_ref(), wide);
                    }
                    // RZS: the pass proof's kind (once per template) and, for the census, the replies its zone
                    // covers (the replay work spent on them is counted below)
                    let mut cov: Vec<bool> = Vec::new();
                    if self.o.rzs_census || self.o.rzs > 0 {
                        if self.rzs_seen.len() >= 1 << 16 {
                            self.rzs_seen.clear();
                        }
                        let first = self.rzs_seen.insert(tkey);
                        if self.o.rzs_census || first {
                            let mvs: Vec<u16> = ch.iter().map(|c| c.mv).collect();
                            let (kind, z, cv) = self.rzs_cover(pos, &mut tmpl, &mvs, self.o.rzs_census);
                            if first {
                                self.stats.rzs_kind[kind] += 1;
                                if let (Some(zz), true) = (&z, self.o.rzs_survey) {
                                    self.stats.rzs_survey[(zz.q.min(3) as usize) * 2 + zz.ct.min(1) as usize] += 1;
                                }
                                for (k, c) in ch.iter().enumerate() {
                                    if c.pn != 0 && c.dn != 0 {
                                        let dc = zone::dist_class(pos, c.mv as usize);
                                        self.stats.rzs_open[dc] += 1;
                                        self.stats.rzs_cov[dc] += cv[k] as u64;
                                        if z.is_some() {
                                            self.stats.rzs_zoned_open[dc] += 1;
                                        }
                                    }
                                }
                            }
                            if self.o.rzs_census {
                                cov = cv;
                            }
                        }
                    }
                    let mut transferred = 0u32;
                    if self.o.zone_transfer > 0 && !self.o.threat_mode {
                        // replies the pass proof cannot see are won by it as it stands (zone.rs): no replay
                        for c in ch.iter_mut() {
                            if c.pn == 0 || c.dn == 0 || self.out_of_budget() {
                                continue;
                            }
                            pos.make(c.mv as usize);
                            let t = self.try_transfer(pos, &mut tmpl, depth + 1, zone::SITE_PASS);
                            if t == zone::Transfer::Made {
                                self.stats.pass_transfers += 1;
                                transferred += 1;
                            }
                            if t != zone::Transfer::No {
                                c.pn = 0;
                                c.dn = INF;
                            }
                            pos.undo();
                        }
                    }
                    // replies far from the last stones first (most likely to be refuted by the pass proof); stop
                    // replaying at this node once replays mostly fail here
                    let last = pos.hist[pos.move_count.saturating_sub(1)] as usize;
                    let mut order: Vec<usize> = (0..ch.len()).collect();
                    order.sort_by_key(|&k| std::cmp::Reverse(cheb(ch[k].mv as usize, last)));
                    let budget = self.o.sim_budget;
                    // transfers count as replayed tries, up to half the rule's minimum: they took the far replies the
                    // replays would mostly have proven, but a node with dozens of them must still give up on the
                    // near ones once those mostly fail
                    let mut seed = transferred.min(self.giveup.0 / 2);
                    // `--near-seed` (src/ib.rs): the far replies `--near` dropped here stand for the replays the board
                    // run makes first (far first) and mostly proves
                    let ibo = crate::ib::get();
                    let nd = crate::ib::near_d();
                    if ibo.near_seed && nd > 0 {
                        seed = self.giveup.0 / 2;
                    }
                    // `--near-seed-full`: every reply `--near` dropped (and any merged away) counts, as the board run's
                    // far replies, replayed first and mostly proven, do there
                    if ibo.near_seed_full && nd > 0 {
                        seed = seed.max((N * N).saturating_sub(pos.n_stones + ch.len()) as u32);
                    }
                    let t_sim = std::time::Instant::now();
                    let (mut tries, mut hits) = (seed, seed);
                    for (i, &k) in order.iter().enumerate() {
                        if ch[k].pn == 0 || ch[k].dn == 0 || self.out_of_budget() {
                            continue;
                        }
                        if tries >= self.giveup.0 && hits * self.giveup.1 < tries {
                            self.stats.sim_giveups += 1;
                            self.stats.sim_skipped += order[i..].iter().filter(|&&j| ch[j].pn != 0 && ch[j].dn != 0).count() as u64;
                            break;
                        }
                        let c = &mut ch[k];
                        // a replay the memo holds as failed counts as a failed try (at no cost), so a re-entered
                        // node gives up where it gave up before instead of re-running the same failures
                        tries += 1;
                        pos.make(c.mv as usize);
                        let mk = mix64(pos.keys[0] ^ tkey);
                        if self.memo_failed(mk, budget) {
                            self.stats.memo_hits += 1;
                            pos.undo();
                            continue;
                        }
                        self.stats.sim_tries += 1;
                        let n0 = self.stats.sim_nodes;
                        let saved = self.begin_probe(self.o.pass_replay_probe);
                        let (rr, _) = self.sim_counted(pos, &mut tmpl, depth + 1, budget);
                        self.end_probe(saved);
                        if !cov.is_empty() {
                            let steps = self.stats.sim_nodes - n0;
                            self.stats.rzs_steps[1] += steps;
                            if cov[k] {
                                self.stats.rzs_steps[0] += steps;
                                self.stats.rzs_rep[1] += 1;
                                self.stats.rzs_rep[0] += (rr == Replay::Proven) as u64;
                            }
                        }
                        match rr {
                            Replay::Proven => {
                                self.stats.sim_hits += 1;
                                hits += 1;
                                c.pn = 0;
                                c.dn = INF;
                            }
                            Replay::Failed => self.memo_put(mk, MEMO_FOREVER),
                            Replay::Budget if self.memo_budget => self.memo_put(mk, (budget.max(0) as u64).min(MEMO_FOREVER - 1)),
                            _ => {}
                        }
                        pos.undo();
                    }
                    self.stats.sim_us[0] += t_sim.elapsed().as_micros() as u64;
                    pass_pending = false;
                    continue;
                }
                if pdn == 0 {
                    flip_side(pos);
                    pass_pending = false;
                    continue;
                }
                let (npn, ndn) = (ppn.saturating_add(pc).min(INF), pdn);
                if npn >= thpn || ndn >= thdn || self.out_of_budget() {
                    flip_side(pos);
                    self.put(pos, npn, ndn, NOMOVE, self.stats.mid_calls - calls0, false);
                    self.stats.wn_wide_passret += wide as u64;
                    self.wide_done(ckey, &moves, &ch, ce, wide);
                    return (npn, ndn);
                }
                self.stats.pass_tries += 1;
                pv = Some(self.mid(pos, thpn - pc, thdn, depth + 1));
                flip_side(pos);
                continue;
            }
            // `WN_DEFER` / `WN_LAZY`: the children (the first chunk), once the pass stage is over
            if ch.is_empty() {
                let to = if lazy { LAZY_CHUNK.min(moves.len()) } else { moves.len() };
                self.setup_children(pos, &moves, to, &mut ch, ce.as_ref(), wide);
            }
            // results found elsewhere (another path, another thread, a replay) since the children were read:
            // every open child, or (`WN_ROTATE`, at nodes with more than `ROT_N` children) the next `ROT_N` open
            // ones in turn
            let tr = std::time::Instant::now();
            let n = ch.len();
            let filt = wn & WN_FILTER != 0;
            let rotating = !filt && wn & WN_ROTATE != 0 && n > ROT_N;
            let (mut probes, mut hit) = (0u64, 0u64);
            if filt {
                // `WN_FILTER`: only children whose bucket saw a decided store since they were read
                let mut skipped = 0u64;
                for c in ch.iter_mut() {
                    if c.pn != 0 && c.dn != 0 {
                        let e = self.tt.epoch(c.key);
                        if e == c.seen {
                            skipped += 1;
                            continue;
                        }
                        c.seen = e;
                        probes += 1;
                        if let Some((pn, dn)) = self.look(c.key) {
                            if pn == 0 || dn == 0 {
                                hit += 1;
                                c.pn = pn;
                                c.dn = dn;
                            }
                        }
                    }
                }
                self.stats.wn_filter_skip += skipped;
            } else if rotating {
                let (mut steps, mut k) = (0usize, rot % n);
                while probes < ROT_N as u64 && steps < n {
                    let c = &mut ch[k];
                    if c.pn != 0 && c.dn != 0 {
                        probes += 1;
                        if let Some((pn, dn)) = self.look(c.key) {
                            if pn == 0 || dn == 0 {
                                hit += 1;
                                c.pn = pn;
                                c.dn = dn;
                            }
                        }
                    }
                    k += 1;
                    if k == n {
                        k = 0;
                    }
                    steps += 1;
                }
                rot = k;
            } else {
                for c in ch.iter_mut() {
                    if c.pn != 0 && c.dn != 0 {
                        probes += 1;
                        if let Some((pn, dn)) = self.look(c.key) {
                            if pn == 0 || dn == 0 {
                                hit += 1;
                                c.pn = pn;
                                c.dn = dn;
                            }
                        }
                    }
                }
            }
            self.stats.wn_reread += probes;
            self.stats.wn_reread_hit += hit;
            self.stats.wn_reread_ns += tr.elapsed().as_nanos() as u64;
            // aggregate
            let (mut pn, mut dn) = if or { (INF, 0u32) } else { (0u32, INF) };
            let (mut b1, mut v1, mut v2) = (usize::MAX, u32::MAX, u32::MAX);
            let lim = if or { active } else { ch.len() };
            for (k, c) in ch.iter().enumerate().take(lim) {
                if or {
                    pn = pn.min(c.pn);
                    dn = dn.saturating_add(c.dn).min(INF);
                } else {
                    pn = pn.saturating_add(c.pn).min(INF);
                    dn = dn.min(c.dn);
                }
                let v = if or { c.pn } else { c.dn };
                if v < v1 {
                    v2 = v1;
                    v1 = v;
                    b1 = k;
                } else if v < v2 {
                    v2 = v;
                }
            }
            // `WN_LAZY`: the replies not set up yet, as one child: each priced at the mean proof number of the open
            // replies set up (at least 1), disproof number 1 (a fresh reply's)
            let rem = moves.len() - ch.len();
            if rem > 0 {
                let (mut s, mut no) = (0u64, 0u64);
                for c in &ch {
                    if c.pn != 0 && c.dn != 0 {
                        s += c.pn as u64;
                        no += 1;
                    }
                }
                let mean = if wn & WN_REM1 != 0 || no == 0 { 1 } else { (s / no).max(1) };
                pn = pn.saturating_add((rem as u64 * mean).min(INF as u64) as u32).min(INF);
                dn = dn.min(1);
                if 1 < v1 {
                    v2 = v1;
                    b1 = REM;
                } else if 1 < v2 {
                    v2 = 1;
                }
            }
            // an attacker move proven outside the active slice (by the table, a re-read or a replay) proves the node
            // (`WN_OUTSIDE`; counted either way)
            if or && pn != 0 && active < ch.len() && ch[active..].iter().any(|c| c.pn == 0) {
                if !outside_seen {
                    outside_seen = true;
                    self.stats.wn_or_outside += 1;
                }
                if wn & WN_OUTSIDE != 0 {
                    pn = 0;
                    dn = INF;
                }
            }
            if or && dn == 0 && active < ch.len() {
                #[cfg(feature = "labels")]
                if lab_force && active == 1 {
                    labels::fallback(lab_k);
                }
                self.stats.widenings += 1;
                active = (active + step).min(ch.len());
                continue;
            }
            // D16 `--oracle-keep-dn`: a forced node's disproof number over its normal window (the forced child is
            // still the only one searched: b1 = 0, and its proof-number threshold has no sibling to compete with)
            #[cfg(feature = "labels")]
            if lab_force && active == 1 && pn != 0 && dn != 0 && labels::keep_dn() {
                for c in &ch[1..step.min(ch.len())] {
                    dn = dn.saturating_add(c.dn).min(INF);
                }
            }
            if pn == 0 || dn == 0 || pn >= thpn || dn >= thdn || self.out_of_budget() {
                let best = if or && pn == 0 { ch.iter().find(|c| c.pn == 0).map(|c| c.mv).unwrap_or(NOMOVE) } else { NOMOVE };
                if or && pn == 0 && best != NOMOVE {
                    self.win_hist[depth.min(63) * SIZE + best as usize] += 1;
                }
                self.put(pos, pn, dn, best, self.stats.mid_calls - calls0, false);
                self.wide_done(ckey, &moves, &ch, ce, wide);
                #[cfg(feature = "labels")]
                if lab_force {
                    labels::forced_end(pn, dn, ch[0].pn == 0);
                }
                #[cfg(feature = "labels")]
                if !lab_calls.is_empty() {
                    self.lab_visit(pos, &ch, &lab_calls, pn == 0, self.stats.mid_calls - calls0);
                }
                return (pn, dn);
            }
            if b1 == REM {
                // `WN_LAZY`: the remainder is the most-proving child: set up its next chunk
                let to = (ch.len() + LAZY_CHUNK).min(moves.len());
                self.setup_children(pos, &moves, to, &mut ch, ce.as_ref(), wide);
                self.stats.wn_lazy_chunks += 1;
                continue;
            }
            if rotating {
                // `WN_ROTATE`: the child about to be searched is read again first
                self.stats.wn_reread += 1;
                if let Some((pn, dn)) = self.look(ch[b1].key) {
                    if pn == 0 || dn == 0 {
                        self.stats.wn_reread_hit += 1;
                        ch[b1].pn = pn;
                        ch[b1].dn = dn;
                        continue;
                    }
                }
            }
            // 1+epsilon thresholds
            let ed = self.o.eps_div.max(1) as u64;
            let grow = |v: u32| -> u32 { if v >= INF { INF } else { (v as u64 + v as u64 / ed + 1).min(INF as u64) as u32 } };
            let c = &ch[b1];
            let (cth_pn, cth_dn) = if or {
                (thpn.min(grow(v2)), thdn - (dn - c.dn))
            } else {
                (thpn - (pn - c.pn), thdn.min(grow(v2)))
            };
            let mv = c.mv;
            if !ch[b1].searched {
                ch[b1].searched = true;
                if !or {
                    self.stats.wn_and_searched += 1;
                    self.stats.wn_wide_searched += wide as u64;
                }
            }
            pos.make(mv as usize);
            #[cfg(feature = "labels")]
            let lab_c0 = self.stats.mid_calls;
            let r = self.mid(pos, cth_pn.max(1), cth_dn.max(1), depth + 1);
            #[cfg(feature = "labels")]
            if let Some(x) = lab_calls.get_mut(b1) {
                *x += self.stats.mid_calls - lab_c0;
            }
            // D16 `--oracle-budget`: the forced child's calls; past the budget the window widens to the normal one
            #[cfg(feature = "labels")]
            if lab_force && b1 == 0 && active == 1 && labels::spend(lab_k, self.stats.mid_calls - lab_c0) {
                active = step.min(ch.len());
                lab_force = false;
            }
            pos.undo();
            ch[b1].pn = r.0;
            ch[b1].dn = r.1;
        }
    }

    /// Whether defender-to-move `pos` is a quiet node: its df-pn list is full width (no four or capture win to
    /// answer, no continuous-four win for the attacker after a pass). `--near-quiet` in the tree (src/ib.rs).
    pub fn quiet_defender(&mut self, pos: &mut Position) -> bool {
        pos.to_move != self.attacker && self.gen_moves_inner(pos, self.root_depth + 1).1
    }

    /// The defender's moves at a defender-to-move root (the zone after a pass, or every move when quiet).
    pub fn root_replies(&mut self, pos: &mut Position) -> Vec<u16> {
        self.use_mcache = false;
        self.gen_moves(pos, 1).0.into_iter().map(|x| x.0).collect()
    }

    /// Sets the repair budget of the plain replays that follow (`ProveOpts::replay_repair`, fix 5: the proof
    /// tree's replays; 0 off) and returns the one it replaces. A mapped replay sets its own.
    pub fn set_repair(&mut self, n: u64, plain: bool) -> (u64, bool) {
        (std::mem::replace(&mut self.repair_nodes, n), std::mem::replace(&mut self.repair_plain, plain))
    }

    /// Proves `pr` by replaying the table's proof of template `pt` (both attacker to move); see `simulate`. Its
    /// continuous-four searches get `ProveOpts::replay_probe` nodes (0: `probe_nodes`).
    pub fn replay(&mut self, pr: &mut Position, pt: &Position, budget: i64) -> bool {
        let mut t = Box::new(pt.clone());
        self.stats.sim_tries += 1;
        let saved = self.begin_probe(self.o.replay_probe);
        let soft = std::mem::replace(&mut self.soft_store, self.o.replay_soft);
        let t_sim = std::time::Instant::now();
        let (how, root_best) = self.sim_counted(pr, &mut t, 0, budget);
        let ok = how == Replay::Proven;
        self.stats.sim_us[1] += t_sim.elapsed().as_micros() as u64;
        self.soft_store = soft;
        self.end_probe(saved);
        if ok {
            self.stats.sim_hits += 1;
            // `replay_soft`: the replayed position itself is stored as any proof (a step below it may be dropped)
            if self.o.replay_soft && !self.tt.get(pr.tkey()).is_some_and(|e| e.pn == 0) {
                let b = if pr.to_move == self.attacker { self.tt.get(pt.tkey()).filter(|e| e.pn == 0).map_or(NOMOVE, |e| actual_move(pt, e.best)) } else { NOMOVE };
                // a twin's move is the template's cell: its image here (NOMOVE where it has none)
                let b = if b == NOMOVE { b } else { self.to_real(b) };
                // with repairs the root may be proven by a repair (its own store dropped by the soft store), not
                // by the template's move: the move that did prove it (NOMOVE: none)
                let b = if self.repair_nodes > 0 { root_best } else { b };
                self.put(pr, 0, INF, b, 0, true);
            }
        }
        ok
    }

    /// `replay` of a twin's proof (twin.rs): template `pt` is a position on other cells, and `map` takes the real
    /// cells to its cells. The template's attacker moves are mapped into the real position; every defender reply
    /// is generated in the real position and mapped into the template (a reply with no counterpart there is met
    /// only by the template node's own pass proof); leaves are solved again in the real position. So, as for any
    /// replay, the template only proposes the attacker's moves. With `ProveOpts::twin_hint`, quiet defender nodes
    /// and leaves get the four-line hint (twin.rs). A failure is memoized in the worker's failure memo (keyed by
    /// both positions as they stand, with the budget it failed on), so the same pair is not replayed again.
    pub fn replay_mapped(&mut self, pr: &mut Position, pt: &Position, map: &crate::twin::CellMap, budget: i64) -> bool {
        use crate::twin::COUNTERS;
        let h = mix64(pr.keys[0] ^ mix64(pt.keys[0] ^ 0x7477_696e_7265_706c));
        if self.memo_failed(h, budget) {
            COUNTERS.memo.fetch_add(1, Relaxed);
            return false;
        }
        let (n0, f0) = (self.stats.sim_nodes, self.stats.sim_fail[0]);
        self.cmap = Some(Box::new(map.clone()));
        let r0 = self.set_repair(self.o.twin_repair, false);
        let ok = self.replay(pr, pt, budget);
        self.set_repair(r0.0, r0.1);
        self.cmap = None;
        COUNTERS.tries.fetch_add(1, Relaxed);
        COUNTERS.steps.fetch_add(self.stats.sim_nodes - n0, Relaxed);
        if ok {
            COUNTERS.hits.fetch_add(1, Relaxed);
        } else if !self.stop.is_some_and(|s| s.load(Relaxed)) && self.stats.mid_calls < self.limit {
            self.memo_put(h, if self.stats.sim_fail[0] == f0 { MEMO_FOREVER } else { budget.max(0) as u64 });
        }
        ok
    }

    /// The template's continuous-four line at `pt` (after a pass with `pass`), mapped into the real position: its
    /// main line's attacker moves in order, then the other attacker moves of its proof tree (the four-line hint).
    fn template_line(&mut self, pt: &mut Position, pass: bool) -> Option<Vec<u16>> {
        if pass {
            flip_side(pt);
        }
        self.vcf.limit = self.o.probe_nodes;
        let r = self.vcf.solve_zone(pt, self.o.vcf_depth);
        let za = std::mem::take(&mut self.vcf.zone_att);
        if pass {
            flip_side(pt);
        }
        let line = r?;
        let mut h: Vec<u16> = Vec::new();
        for c in line.iter().step_by(2).map(|&c| c as u16).chain(za) {
            let m = self.to_real(c);
            if m != crate::twin::NOCELL && !h.contains(&m) {
                h.push(m);
            }
        }
        Some(h)
    }

    /// Replies of `ms` (at a real defender node) whose counterpart in template `pt` is missing, not playable or not
    /// proven in the table.
    fn uncovered(&mut self, pt: &mut Position, ms: &[(u16, u32)]) -> usize {
        let mut n = 0;
        for &(m, _) in ms {
            let mt = self.to_tpl(m);
            let ok = mt != crate::twin::NOCELL && pt.board[mt as usize] == EMPTY && pt.is_legal(mt as usize) && {
                pt.make(mt as usize);
                let p = self.tt.get(pt.tkey()).is_some_and(|e| e.pn == 0);
                pt.undo();
                p
            };
            n += !ok as usize;
        }
        n
    }

    /// The four-line hint at a quiet defender node of a mapped replay: when the real list `ms` leaves replies the
    /// template does not cover, the template's continuous-four line after a pass is tried first by a second search
    /// in the real position (after a pass), and the zone list of the win it finds (with the defender's global
    /// counters, as `gen_moves_inner` makes it) is returned when it leaves fewer replies uncovered. Not under
    /// `no_zone`.
    fn hinted_list(&mut self, pr: &mut Position, pt: &mut Position, ms: &[(u16, u32)]) -> Option<Vec<(u16, u32)>> {
        use crate::twin::COUNTERS;
        if self.o.no_zone {
            return None;
        }
        let unc0 = self.uncovered(pt, ms);
        if unc0 == 0 {
            return None;
        }
        COUNTERS.hint_nodes.fetch_add(1, Relaxed);
        let hint = self.template_line(pt, true)?;
        let me = pr.to_move;
        flip_side(pr);
        self.vcf.limit = self.o.probe_nodes;
        self.vcf.hint = hint;
        let z = self.vcf.solve_zone(pr, self.o.vcf_depth).map(|_| self.vcf.zone().clone());
        self.vcf.hint.clear();
        flip_side(pr);
        let mut z = z?;
        COUNTERS.hint_found.fetch_add(1, Relaxed);
        global_counters(pr, me, &mut z);
        z.sort_unstable();
        z.dedup();
        let t = tables();
        let stab = pr.stabilizer();
        let rep = |c: usize| stab.iter().map(|&s| t.sym[s][c]).min().unwrap_or(c as u16);
        let mut list: Vec<(u16, u32)> = Vec::new();
        for c in z {
            let c = c as usize;
            if pr.board[c] == EMPTY && pr.is_legal(c) && !list.iter().any(|&(m, _)| rep(m as usize) == rep(c)) {
                list.push((c as u16, 1));
            }
        }
        let unc1 = self.uncovered(pt, &list);
        (unc1 < unc0).then(|| {
            COUNTERS.hint_better.fetch_add(1, Relaxed);
            list
        })
    }

    /// A repair inside a mapped replay (`ProveOpts::twin_repair`): where the twin's proof fails at `pr` (its entry
    /// evicted, a leaf that is not a win here, a move or a reply with no counterpart), `pr` itself is searched by
    /// df-pn in the real position, unmapped, for `repair_nodes` MID calls (`scale` times that for a pass position;
    /// 10 and 100 times that again if it stays open) taken from the replay's budget, as a reply job of the proof
    /// tree would search it. Only a df-pn proof of the very position counts, so nothing new is trusted. No repairs
    /// nest.
    fn repair(&mut self, pr: &mut Position, depth: usize, budget: &mut i64, scale: u64) -> bool {
        use crate::twin::COUNTERS;
        if self.repair_nodes == 0 || *budget <= 0 || self.stop.is_some_and(|s| s.load(Relaxed)) {
            return false;
        }
        if pr.winner != 0 {
            return pr.winner == self.attacker;
        }
        if let Some(e) = self.tt.get(pr.tkey()) {
            if e.pn == 0 {
                return true;
            }
            if e.dn == 0 && e.width == ANYW {
                return false;
            }
        }
        let saved = (self.cmap.take(), self.repair_nodes, self.limit, self.root_depth);
        let base = self.repair_nodes.saturating_mul(scale);
        self.repair_nodes = 0;
        self.root_depth = depth;
        let c0 = self.stats.mid_calls;
        // escalating: a node the first search does not prove gets 10 and then 100 times its budget (each search
        // resumes from what the table holds), since one node left unproven fails the whole replay
        let (mut pn, mut n) = (1, base);
        for _ in 0..3 {
            let left = (*budget - (self.stats.mid_calls - c0) as i64).max(0) as u64;
            if left == 0 || self.stop.is_some_and(|s| s.load(Relaxed)) {
                break;
            }
            self.limit = c0 + n.min(left).max(1);
            pn = self.mid(pr, INF - 1, INF - 1, depth).0;
            if pn == 0 || pn >= INF {
                break;
            }
            n = n.saturating_mul(10);
        }
        let used = self.stats.mid_calls - c0;
        (self.cmap, self.repair_nodes, self.limit, self.root_depth) = saved;
        *budget -= used as i64;
        if self.repair_plain {
            REPLAY_FIX[4].fetch_add(1, Relaxed);
            REPLAY_FIX[6].fetch_add(used, Relaxed);
            if pn == 0 {
                REPLAY_FIX[5].fetch_add(1, Relaxed);
            }
        } else {
            COUNTERS.repairs.fetch_add(1, Relaxed);
            COUNTERS.repair_calls.fetch_add(used, Relaxed);
            if pn == 0 {
                COUNTERS.repair_hits.fetch_add(1, Relaxed);
            }
        }
        pn == 0
    }

    /// At quiet defender node `pr` of a mapped replay with repairs: reply `m` proven by replaying `pr`'s own pass
    /// proof (no map: a plain pass-proof replay, as df-pn's pass stage makes one), the pass position proven first
    /// by a repair when the table does not hold it. `own`: whether that pass proof is available (None: not
    /// looked at yet at this node).
    fn own_pass(&mut self, pr: &mut Position, m: u16, depth: usize, budget: &mut i64, own: &mut Option<bool>) -> bool {
        use crate::twin::COUNTERS;
        if self.repair_nodes == 0 || *budget <= 0 {
            return false;
        }
        let mut pp = pr.clone();
        flip_side(&mut pp);
        if own.is_none() {
            let have = self.tt.get(pp.tkey()).is_some_and(|e| e.pn == 0) || self.repair(&mut pp, depth + 1, budget, 10);
            *own = Some(have);
        }
        if *own != Some(true) {
            return false;
        }
        if self.repair_plain {
            REPLAY_FIX[7].fetch_add(1, Relaxed);
        } else {
            COUNTERS.own_pass.fetch_add(1, Relaxed);
        }
        let saved = self.cmap.take();
        let mut q = pr.clone();
        q.make(m as usize);
        let ok = self.simulate(&mut q, &mut pp, depth + 1, budget);
        self.cmap = saved;
        if ok {
            if self.repair_plain {
                REPLAY_FIX[8].fetch_add(1, Relaxed);
            } else {
                COUNTERS.own_pass_hits.fetch_add(1, Relaxed);
            }
        }
        ok
    }

    /// Diagnostics (`dbg`) at a defender node of a mapped replay: when replies of the real list `ms` have no proven
    /// counterpart, both positions, both lists (the template's mapped into real cells) and both continuous-four lines
    /// after a pass.
    fn debug_mapped_node(&mut self, pr: &mut Position, pt: &mut Position, ms: &[(u16, u32)], full: bool, depth: usize) {
        let nm = |c: u16| if c == crate::twin::NOCELL { "-".to_string() } else { cell_name(c as usize) };
        let mut unc = Vec::new();
        for &(m, _) in ms {
            let mt = self.to_tpl(m);
            let st = if mt == crate::twin::NOCELL {
                "no counterpart".to_string()
            } else if pt.board[mt as usize] != EMPTY || !pt.is_legal(mt as usize) {
                "not playable".to_string()
            } else {
                pt.make(mt as usize);
                let e = self.tt.get(pt.tkey());
                flip_side(pt);
                let pass = self.tt.get(pt.tkey()).map(|e| (e.pn, e.dn, e.width, e.work));
                flip_side(pt);
                pt.undo();
                if e.is_some_and(|e| e.pn == 0) {
                    continue;
                }
                format!("entry {:?} (pass after it {pass:?})", e.map(|e| (e.pn, e.dn, e.width, e.work)))
            };
            unc.push(format!("{} (template {}): {st}", nm(m), nm(mt)));
        }
        if unc.is_empty() {
            return;
        }
        let ln = |p: &Position| p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
        eprintln!("mapped replay, depth {depth}: here [{}] / template [{}]; {} replies here (full {full}), uncovered {}: {}", ln(pr), ln(pt), ms.len(), unc.len(), unc.join("; "));
        let (mt, full_t) = self.gen_moves_raw(pt, depth);
        let mapped: Vec<String> = mt.iter().map(|x| nm(self.to_real(x.0))).collect();
        eprintln!("  list here {:?}", ms.iter().map(|x| cell_name(x.0 as usize)).collect::<Vec<_>>());
        eprintln!("  template list (full {full_t}) in real cells {:?}", mapped);
        let (ct, co, probe) = (self.o.capture_threats, self.o.capture_opens, self.o.probe_nodes);
        let fz = |p: &mut Position| {
            flip_side(p);
            let mut v = Vcf::with_bits(probe, 10).with_capture_threats(ct).with_capture_opens(co);
            let r = v.solve_zone(p, 10).map(|l| l.iter().map(|&c| c as u16).collect::<Vec<_>>());
            flip_side(p);
            r
        };
        let lr = fz(pr).map(|l| l.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>());
        let lt = fz(pt).map(|l| l.iter().map(|&c| nm(self.to_real(c))).collect::<Vec<_>>());
        eprintln!("  fresh VCF after pass: here {lr:?} / template (in real cells) {lt:?}");
        let pe = {
            flip_side(pt);
            let e = self.tt.get(pt.tkey()).map(|e| (e.pn, e.dn, e.width, e.work));
            flip_side(pt);
            e
        };
        eprintln!("  template node entry {:?}, its pass entry {pe:?}", self.tt.get(pt.tkey()).map(|e| (e.pn, e.dn, e.width, e.work)));
    }

    /// The four-line hint at an attacker leaf of a mapped replay that the real position's own continuous-four
    /// search did not win: the template's line, mapped, tried first. A win found is stored as `terminal` stores one.
    fn hinted_leaf(&mut self, pr: &mut Position, pt: &mut Position) -> bool {
        let Some(hint) = self.template_line(pt, false) else { return false };
        self.vcf.limit = self.o.probe_nodes;
        self.vcf.hint = hint;
        let r = self.vcf.solve(pr, self.o.vcf_depth).is_some();
        self.vcf.hint.clear();
        if r {
            crate::twin::COUNTERS.hint_leaves.fetch_add(1, Relaxed);
            self.stats.vcf_wins += 1;
            self.put(pr, 0, INF, NOMOVE, 1, true);
        }
        r
    }

    /// `simulate` with a fresh budget, its steps counted by how it ended.
    fn sim_counted(&mut self, pr: &mut Position, pt: &mut Position, depth: usize, budget: i64) -> (Replay, u16) {
        let (n0, f0) = (self.stats.sim_nodes, self.stats.sim_fail[0]);
        let mut b = budget;
        self.sim_last = None;
        // a replay can run inside this one (a repair's df-pn has its own pass stage): the root and its move are
        // restored when it returns
        let saved = (self.sim_root, self.sim_best);
        self.sim_root = depth;
        self.sim_best = NOMOVE;
        let ok = self.simulate(pr, pt, depth, &mut b);
        let root_best = self.sim_best;
        (self.sim_root, self.sim_best) = saved;
        // a budget cut-off fails every step after it (the replay budget only shrinks, the search's limit and stop
        // flag stay hit), so a failed replay with no cut-off failed for good; one with budget left was stopped
        let how = if ok {
            Replay::Proven
        } else if self.stats.sim_fail[0] == f0 {
            Replay::Failed
        } else if b < 0 {
            Replay::Budget
        } else {
            Replay::Stopped
        };
        self.stats.sim_steps[how as usize] += self.stats.sim_nodes - n0;
        if how == Replay::Failed {
            if let Some(c) = self.sim_last.take() {
                self.stats.sim_cause[c.kind as usize] += 1;
                self.stats.sim_cause_depth[c.depth.min(15)] += 1;
                if matches!(c.kind, 1 | 2 | 9) {
                    self.stats.uncov_dist[c.dist.min(9) as usize] += 1;
                    self.stats.uncov_kind[c.node as usize] += 1;
                    self.stats.uncov_listed[c.listed as usize] += 1;
                }
            }
        }
        (how, root_best)
    }

    /// Records a replay failure of `kind` at absolute depth `depth` (diagnostics).
    fn sim_fail_at(&mut self, kind: u8, depth: usize) {
        self.sim_last = Some(SimCause { kind, depth: depth.saturating_sub(self.sim_root), dist: 0, node: 0, listed: 2 });
    }

    /// Whether the failure memo holds replay `h` as failed with at least `budget` (or for good).
    fn memo_failed(&self, h: u64, budget: i64) -> bool {
        if self.fmemo.is_empty() || self.memo_bits == 0 {
            return false;
        }
        let e = self.fmemo[h as usize & (self.fmemo.len() - 1)];
        e != 0 && (e ^ h) >> MEMO_BUDGET_BITS == 0 && {
            let b = e & MEMO_FOREVER;
            b == MEMO_FOREVER || budget.max(0) as u64 <= b
        }
    }

    /// Records replay `h` as failed with budget `b` (`MEMO_FOREVER`: failed with budget left).
    fn memo_put(&mut self, h: u64, b: u64) {
        let bits = self.memo_bits.min(MEMO_BUDGET_BITS);
        if bits == 0 {
            return;
        }
        if self.fmemo.len() != 1 << bits {
            self.fmemo = vec![0; 1 << bits];
        }
        let n = self.fmemo.len();
        self.fmemo[h as usize & (n - 1)] = (h >> MEMO_BUDGET_BITS << MEMO_BUDGET_BITS) | b.min(MEMO_FOREVER);
        self.stats.memo_stores += 1;
    }

    /// Replays the proof of template position `pt` (read from the table) in `pr`: the attacker plays the stored
    /// best move, every defender move generated in `pr` must have a proven counterpart in the template (or be met
    /// by the template's own pass proof), and leaves are re-solved. Successes are stored as proofs. The template
    /// only proposes moves (a `LOADED` one too, with `loaded_hints`): what proves `pr` is the checks made in `pr`
    /// itself (its own wins, continuous fours and table proofs at the leaves), so a template with holes or a wrong
    /// best move can only make the replay fail. A change to what a replay checks (or to the defender moves it
    /// generates) must bump `PROOF_EPOCH`: saved proofs made by the old checks are then refused on reload.
    /// Reviewed for `ProveOpts::replay_probe` / `pass_replay_probe` (1 December): they change only the node limit
    /// of the continuous-four searches here, so a leaf is still proven only by a continuous-four win found in the
    /// real position, and a defender node's list is still the zone of such a win (the rule every job uses) or
    /// every legal move. No proof of a new kind, so no bump.
    fn simulate(&mut self, pr: &mut Position, pt: &mut Position, depth: usize, budget: &mut i64) -> bool {
        *budget -= 1;
        // replay steps count against the search budget like MID calls
        self.stats.mid_calls += 1;
        self.stats.sim_nodes += 1;
        if *budget < 0 || self.out_of_budget() {
            self.stats.sim_fail[0] += 1;
            self.sim_fail_at(0, depth);
            return false;
        }
        let att = self.attacker;
        if pr.winner != 0 {
            if pr.winner != att {
                self.sim_fail_at(7, depth);
            }
            return pr.winner == att;
        }
        if pt.winner != 0 {
            // the template's game ended here but this one did not
            self.sim_fail_at(5, depth);
            return false;
        }
        if let Some(e) = self.tt.get(pr.tkey()) {
            if e.pn == 0 {
                return true;
            }
            if e.dn == 0 && e.width == ANYW {
                self.sim_fail_at(6, depth);
                return false;
            }
        }
        if pr.winning_move(pr.to_move).is_some() {
            if pr.to_move != att {
                self.sim_fail_at(7, depth);
            }
            return pr.to_move == att;
        }
        if depth >= self.o.max_depth as usize {
            self.sim_fail_at(8, depth);
            return false;
        }
        // a `LOADED` template (no complete tree in the table) only with `loaded_hints`: it supplies the best move
        // alone, and every step below is checked here as for any template
        let hints = self.loaded_hints();
        let Some(et) = self.tt.get(pt.tkey()).filter(|e| e.pn == 0 && (e.width != LOADED || hints)) else {
            // the template's entry is gone (the table evicts cheap proofs first) or was never there: an attacker
            // node may still be a continuous-four win here
            if pr.to_move == att && self.terminal(pr, depth) == Some(true) {
                return true;
            }
            if pr.to_move == att && self.cmap.is_some() && self.o.twin_hint && self.hinted_leaf(pr, pt) {
                return true;
            }
            if self.repair(pr, depth, budget, 1) {
                return true;
            }
            self.stats.sim_fail[1] += 1;
            self.sim_fail_at(1, depth);
            if self.dbg {
                eprintln!("replay fail (template not proven) at depth {depth}: here {:?} template {:?} template entry {:?}", pr.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), pt.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), self.tt.get(pt.tkey()));
            }
            return false;
        };
        let or = pr.to_move == att;
        if or {
            let bt = actual_move(pt, et.best);
            if bt == NOMOVE {
                // the template was proven without a tree here (continuous fours, or a stored leaf): solve again
                let mut r = self.terminal(pr, depth) == Some(true);
                if !r && self.cmap.is_some() && self.o.twin_hint {
                    r = self.hinted_leaf(pr, pt);
                }
                if !r {
                    r = self.repair(pr, depth, budget, 1);
                }
                if !r {
                    if self.dbg {
                        eprintln!("replay fail (leaf not a win here) at depth {depth}: here {:?}", pr.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>());
                    }
                    self.stats.sim_fail[2] += 1;
                    self.sim_fail_at(3, depth);
                }
                return r;
            }
            // the move in the real position: the template's own cell, or its image under a twin's map
            let b = self.to_real(bt);
            if b == crate::twin::NOCELL || pr.board[b as usize] != EMPTY || !pr.is_legal(b as usize) || pt.board[bt as usize] != EMPTY {
                if self.repair(pr, depth, budget, 1) {
                    return true;
                }
                if self.dbg {
                    eprintln!("replay fail (move {} unavailable) at depth {depth}: here {:?}", cell_name(bt as usize), pr.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>());
                }
                self.stats.sim_fail[3] += 1;
                self.sim_fail_at(4, depth);
                return false;
            }
            // the template's whole proof holds here when the positions differ only by defender stones it cannot
            // see (zone.rs): no walk
            if self.o.zone_transfer > 0 && self.cmap.is_none() && self.try_transfer(pr, pt, depth, zone::SITE_REPLAY_ATT) != zone::Transfer::No {
                return true;
            }
            if et.width == TRANSFERRED {
                if self.repair(pr, depth, budget, 1) {
                    return true;
                }
                // proven by transfer: the table holds no tree below it
                self.stats.sim_fail[1] += 1;
                self.sim_fail_at(10, depth);
                return false;
            }
            pr.make(b as usize);
            pt.make(bt as usize);
            let r = self.simulate(pr, pt, depth + 1, budget);
            pt.undo();
            pr.undo();
            if r {
                // replayed proofs are cheap to find again: stored with no effort, so searched entries outrank them
                self.put(pr, 0, INF, b, 0, true);
                if depth == self.sim_root {
                    self.sim_best = b;
                }
            } else if self.o.replay_repair_or && self.repair_nodes > 0 && *budget > 0 && self.repair(pr, depth, budget, 1) {
                // the template's move failed here, a df-pn search of this very position proved it (its own move is
                // what the table holds: no store with the template's move, and no root move for `replay`)
                REPLAY_FIX[9].fetch_add(1, Relaxed);
                return true;
            }
            r
        } else {
            let (mut ms, full_here) = self.gen_moves(pr, depth);
            // twin replays: the four-line hint at quiet nodes (twin.rs)
            if self.cmap.is_some() && self.o.twin_hint && pr.n4(att) == 0 && !self.capture_win_threat(pr, att) {
                if let Some(h) = self.hinted_list(pr, pt, &ms) {
                    ms = h;
                }
            }
            if self.dbg && self.cmap.is_none() {
                let (mt, full_t) = self.gen_moves(pt, depth);
                let extra: Vec<String> = ms.iter().filter(|x| !mt.iter().any(|y| y.0 == x.0)).map(|x| cell_name(x.0 as usize)).collect();
                if !extra.is_empty() {
                    let (ct, co) = (self.o.capture_threats, self.o.capture_opens);
                    let fz = |p: &mut Position| {
                        flip_side(p);
                        let mut v = Vcf::with_bits(5000, 10).with_capture_threats(ct).with_capture_opens(co);
                        let r = v.solve_zone(p, 10).map(|l| (l.iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), { let mut z = v.zone().clone(); z.sort(); z.dedup(); z.len() }));
                        flip_side(p);
                        r
                    };
                    eprintln!("  fresh VCF after pass: here {:?} / template {:?}", fz(pr), fz(pt));
                    let gc = |p: &Position| { let mut v = Vec::new(); global_counters(p, p.to_move, &mut v); v.sort(); v.dedup(); v.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>() };
                    eprintln!("  counters here {:?} / template {:?}", gc(pr), gc(pt));
                    eprintln!("  lists here {:?} / template {:?}", ms.iter().map(|x| cell_name(x.0 as usize)).collect::<Vec<_>>(), mt.iter().map(|x| cell_name(x.0 as usize)).collect::<Vec<_>>());
                    let (raw_here, _) = self.gen_moves_raw(pr, depth);
                    let (raw_t, _) = self.gen_moves_raw(pt, depth);
                    eprintln!("  uncached lists here {:?} / template {:?}", raw_here.iter().map(|x| cell_name(x.0 as usize)).collect::<Vec<_>>(), raw_t.iter().map(|x| cell_name(x.0 as usize)).collect::<Vec<_>>());
                    eprintln!("  depth {depth}: {} replies here (full {full_here}), {} in template (full {full_t}); not in template: {:?}", ms.len(), mt.len(), extra);
                }
            }
            if self.dbg && self.cmap.is_some() {
                self.debug_mapped_node(pr, pt, &ms, full_here, depth);
            }
            let node_kind = if pr.n4(att) > 0 { 0 } else if full_here { 2 } else { 1 };
            // a template node with a proven pass (a quiet node): a reply the pass proof's zone cannot see is won by
            // that proof (zone.rs), whatever the template did with it
            let pass_tmpl = self.o.zone_transfer > 0 && self.cmap.is_none() && {
                flip_side(pt);
                let has = self.tt.get(pt.tkey()).is_some_and(|e| e.pn == 0 && e.width != LOADED);
                flip_side(pt);
                has
            };
            // repairs: the real node's own pass proof, once looked up (quiet nodes only)
            let mut own: Option<bool> = if self.repair_nodes > 0 && node_kind != 0 && !self.capture_win_threat(pr, att) { None } else { Some(false) };
            for (m, _) in ms {
                let mut ok = false;
                if pass_tmpl && pr.board[m as usize] == EMPTY {
                    pr.make(m as usize);
                    flip_side(pt);
                    ok = self.try_transfer(pr, pt, depth + 1, zone::SITE_REPLAY_DEF) != zone::Transfer::No;
                    flip_side(pt);
                    pr.undo();
                    if ok {
                        continue;
                    }
                }
                self.sim_last = None;
                // the reply's counterpart in the template (itself, unless a twin's map moves it)
                let mt = self.to_tpl(m);
                let playable = mt != crate::twin::NOCELL && pt.board[mt as usize] == EMPTY && pt.is_legal(mt as usize);
                if playable {
                    pt.make(mt as usize);
                    pr.make(m as usize);
                    ok = self.simulate(pr, pt, depth + 1, budget);
                    pr.undo();
                    pt.undo();
                } else if self.o.own_child && pr.board[m as usize] == EMPTY {
                    // fix 4: the target's own child, proven in the table (often by the template's proof itself: a
                    // sibling that differs only in where one defender stone stands reaches the same position)
                    pr.make(m as usize);
                    ok = self.tt.get(pr.tkey()).is_some_and(|e| e.pn == 0);
                    pr.undo();
                    REPLAY_FIX[0].fetch_add(1, Relaxed);
                    if ok {
                        REPLAY_FIX[1].fetch_add(1, Relaxed);
                    }
                }
                // diagnostics: the failure on the template's own line (the fallbacks below may overwrite it)
                let mut cause = if playable { self.sim_last } else { None };
                if !ok {
                    let rel = (depth + 1).saturating_sub(self.sim_root);
                    let uncovered = if playable { cause.is_some_and(|c| c.kind == 1 && c.depth == rel) } else { true };
                    if uncovered {
                        let dist = (0..SIZE).filter(|&c| pr.board[c] != self.tpl_cell(pt, c)).map(|c| cheb(c, m as usize)).min().unwrap_or(99);
                        let listed = match self.mcache.get(&self.mc_key(pt)) {
                            Some((l, _)) => l.iter().any(|x| x.0 == mt) as u8,
                            None => 2,
                        };
                        let kind = if !playable { 9 } else if listed == 0 { 1 } else { 2 };
                        cause = Some(SimCause { kind, depth: rel, dist: dist.min(9) as u8, node: node_kind, listed });
                    }
                }
                if !ok && *budget >= 0 && self.o.sim_siblings > 0 && mt != crate::twin::NOCELL {
                    // the proofs of the template's nearest other replies (re-checked here like any replay)
                    let (tl, _) = self.gen_moves(pt, depth);
                    let mut near: Vec<u16> = tl.iter().map(|x| x.0).filter(|&x| x != mt && pt.board[x as usize] == EMPTY).collect();
                    near.sort_by_key(|&x| cheb(x as usize, mt as usize));
                    let mut tried = 0;
                    for x in near {
                        if tried >= self.o.sim_siblings || ok || *budget < 0 {
                            break;
                        }
                        pt.make(x as usize);
                        let proven = self.tt.get(pt.tkey()).is_some_and(|e| e.pn == 0);
                        if proven && pr.board[m as usize] == EMPTY {
                            tried += 1;
                            pr.make(m as usize);
                            ok = self.simulate(pr, pt, depth + 1, budget);
                            pr.undo();
                        }
                        pt.undo();
                    }
                }
                if !ok && *budget >= 0 {
                    // the template node's own pass proof
                    flip_side(pt);
                    let has = self.tt.get(pt.tkey()).is_some_and(|e| e.pn == 0);
                    if has {
                        pr.make(m as usize);
                        ok = self.simulate(pr, pt, depth + 1, budget);
                        pr.undo();
                    }
                    flip_side(pt);
                }
                if !ok && *budget >= 0 && self.repair_nodes > 0 {
                    ok = self.own_pass(pr, m, depth, budget, &mut own);
                    if !ok && !playable {
                        pr.make(m as usize);
                        ok = self.repair(pr, depth + 1, budget, 1);
                        pr.undo();
                    }
                }
                if !ok {
                    self.stats.sim_fail[4] += 1;
                    self.sim_last = cause;
                    return false;
                }
            }
            self.put(pr, 0, INF, NOMOVE, 0, true);
            true
        }
    }

    /// The most-proving path from the table (attacker: smallest proof number, defender: smallest disproof
    /// number), with each position's numbers: where the search is spending its effort.
    pub fn frontier(&mut self, pos: &Position, max: usize) -> Vec<(usize, u32, u32, usize)> {
        let mut p = pos.clone();
        let mut out = Vec::new();
        for d in 0..max {
            if p.winner != 0 {
                break;
            }
            let or = p.to_move == self.attacker;
            let (ms, full) = self.gen_moves(&mut p, d);
            if !or && full && self.o.pass_proofs {
                flip_side(&mut p);
                let v = self.look(p.tkey());
                if v.is_none_or(|(pn, dn)| pn != 0 && dn != 0) {
                    let (pn, dn) = v.unwrap_or((1, 1));
                    out.push((PASS_CELL, pn, dn, d));
                    continue;
                }
                flip_side(&mut p);
            }
            let mut best: Option<(u16, u32, u32)> = None;
            for (m, _) in ms {
                p.make(m as usize);
                let e = self.look(p.tkey());
                p.undo();
                // children never searched (not yet activated by widening, say) have no entry: skip them
                let Some((pn, dn)) = e else { continue };
                let v = if or { pn } else { dn };
                if pn != 0 && dn != 0 && best.is_none_or(|b| v < if or { b.1 } else { b.2 }) {
                    best = Some((m, pn, dn));
                }
            }
            let Some((m, pn, dn)) = best else { break };
            out.push((m as usize, pn, dn, d));
            p.make(m as usize);
        }
        out
    }

    /// The main line of a proof from the table: the attacker's best moves, and the defender reply whose proof
    /// is largest by stored effort.
    pub fn main_line(&mut self, pos: &Position, max: usize) -> Vec<usize> {
        let mut p = pos.clone();
        let mut out = Vec::new();
        for _ in 0..max {
            if p.winner != 0 {
                break;
            }
            let Some(e) = self.tt.get(p.tkey()) else { break };
            if e.pn != 0 {
                break;
            }
            let m = if p.to_move == self.attacker {
                actual_move(&p, e.best)
            } else {
                let (ms, _) = self.gen_moves(&mut p, 0);
                let mut best = (NOMOVE, 0u32);
                for (m, _) in ms {
                    p.make(m as usize);
                    let w = self.tt.get(p.tkey()).map(|e| e.work).unwrap_or(0);
                    p.undo();
                    if best.0 == NOMOVE || w > best.1 {
                        best = (m, w);
                    }
                }
                best.0
            };
            if m == NOMOVE {
                break;
            }
            out.push(m as usize);
            p.make(m as usize);
        }
        out
    }

    /// A disproof read back from the table, as indented text, `plies` deep. At an attacker node: every move of
    /// its list (a disproof needs all of them refuted, widening included) with what the table says of the reply
    /// position. At a defender node: the refuting reply (one that wins at once if any, else the least-searched),
    /// how many replies refute, and the pass position's status at quiet nodes. Leaves say why the attacker loses
    /// there. The count returned is the gaps: nodes where the table does not back the disproof (entries evicted,
    /// or a move list that came out different when generated again). A root that is not disproven (an open
    /// search) is explained as far as it goes: its moves not yet refuted show as gaps.
    pub fn explain_disproof(&mut self, pos: &Position, plies: usize) -> (Vec<String>, usize) {
        let mut out = Vec::new();
        let mut gaps = 0;
        let mut p = pos.clone();
        let (st, why) = self.explain_status(&mut p, 0);
        out.push(format!("root ({}): {why}", if p.to_move == self.attacker { "attacker to move" } else { "defender to move" }));
        if !st.is_some_and(|(_, dn)| dn == 0) {
            out.push("the root is not disproven in the table: what is refuted so far".to_string());
            gaps += 1;
        }
        if st.is_none_or(|(pn, _)| pn != 0) {
            self.explain_node(&mut p, 0, plies, &mut out, &mut gaps);
        }
        (out, gaps)
    }

    /// (pn, dn) of a position as a parent node sees it (decided at once, or the table's numbers for this width),
    /// and a description; None: no usable entry
    fn explain_status(&mut self, p: &mut Position, depth: usize) -> (Option<(u32, u32)>, String) {
        let att = self.attacker;
        if p.winner != 0 {
            let how = if p.win_reason == 2 { "captures" } else { "five" };
            return (Some(if p.winner == att { (0, INF) } else { (INF, 0) }), format!("Player {} has won ({how})", p.winner));
        }
        if let Some(c) = p.winning_move(p.to_move) {
            let r = if p.to_move == att { (0, INF) } else { (INF, 0) };
            return (Some(r), format!("Player {} wins at once with {}", p.to_move, cell_name(c)));
        }
        if depth >= self.o.max_depth as usize {
            return (Some((INF, 0)), format!("depth limit ({} plies)", self.o.max_depth));
        }
        let e = self.tt.get(p.tkey());
        let num = |v: u32| if v >= INF { "inf".to_string() } else { v.to_string() };
        match (e, self.look(p.tkey())) {
            (Some(e), Some((pn, dn))) => {
                let why = if pn == 0 {
                    format!("proven ({} steps)", e.work)
                } else if dn == 0 && e.width == ANYW && p.to_move != att {
                    // stored by `terminal`: the defender's own continuous fours
                    let mut v = Vcf::with_bits(self.o.probe_nodes.max(100_000), 18)
                        .with_capture_threats(self.o.capture_threats)
                        .with_capture_opens(self.o.capture_opens);
                    let line = v.solve(p, self.o.vcf_depth).map(|l| l.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "));
                    format!("Player {} has a continuous-four win{}", p.to_move, line.map(|l| format!(": {l}")).unwrap_or_default())
                } else if dn == 0 {
                    format!("refuted ({} steps)", e.work)
                } else {
                    format!("open: pn {} dn {} ({} steps)", num(pn), num(dn), e.work)
                };
                (Some((pn, dn)), why)
            }
            (Some(e), None) => (None, format!("no entry for width {} (one for width {}: pn {} dn {})", self.width, e.width, num(e.pn), num(e.dn))),
            _ => (None, "no table entry".to_string()),
        }
    }

    fn explain_node(&mut self, p: &mut Position, depth: usize, plies: usize, out: &mut Vec<String>, gaps: &mut usize) {
        let ind = "  ".repeat(depth + 1);
        let att = self.attacker;
        let def = 3 - att;
        if depth >= plies {
            return;
        }
        if p.to_move == att {
            let (moves, _) = self.gen_moves(p, depth);
            if moves.is_empty() {
                out.push(format!("{ind}Player {att} has no candidate moves (width {})", self.width));
                return;
            }
            let forced = if p.n4(def) > 0 {
                format!(", forced: Player {def} has a four")
            } else if self.capture_win_threat(p, def) {
                format!(", forced: Player {def} threatens its fifth capture")
            } else {
                String::new()
            };
            let mut kids = Vec::new();
            for &(m, _) in &moves {
                p.make(m as usize);
                let (st, why) = self.explain_status(p, depth + 1);
                p.undo();
                kids.push((m, st, why));
            }
            let refuted = kids.iter().filter(|k| k.1.is_some_and(|(_, dn)| dn == 0)).count();
            out.push(format!("{ind}Player {att} to move: {} moves (width {}{forced}), {refuted} refuted", moves.len(), self.width));
            for (m, st, why) in kids {
                let ok = st.is_some_and(|(_, dn)| dn == 0);
                out.push(format!("{ind}  {}: {}{why}", cell_name(m as usize), if ok { "" } else { "NOT REFUTED: " }));
                if !ok {
                    *gaps += 1;
                    continue;
                }
                // follow searched refutations only (not leaves decided at once or by continuous fours)
                if why.starts_with("refuted") {
                    p.make(m as usize);
                    self.explain_node(p, depth + 1, plies, out, gaps);
                    p.undo();
                }
            }
        } else {
            let (moves, full) = self.gen_moves(p, depth);
            let mut pass = String::new();
            if full && self.o.pass_proofs {
                flip_side(p);
                let (_, why) = self.explain_status(p, depth + 1);
                flip_side(p);
                pass = format!("; pass position: {why}");
            }
            // (immediate win, steps, move, description) of each refuting reply
            let mut refs: Vec<(bool, u32, u16, String)> = Vec::new();
            for &(m, _) in &moves {
                p.make(m as usize);
                let (st, why) = self.explain_status(p, depth + 1);
                if st.is_some_and(|(_, dn)| dn == 0) {
                    let steps = self.tt.get(p.tkey()).map(|e| e.work).unwrap_or(0);
                    let at_once = p.winner != 0 || p.winning_move(p.to_move).is_some() || depth + 1 >= self.o.max_depth as usize;
                    refs.push((at_once, steps, m, why));
                }
                p.undo();
            }
            let kind = if full {
                "quiet, every legal move"
            } else if p.n4(att) > 0 || self.capture_win_threat(p, att) {
                "forced"
            } else {
                "threat zone"
            };
            if refs.is_empty() {
                out.push(format!("{ind}  Player {def}: no refuting reply in the table among {} ({kind}){pass}", moves.len()));
                *gaps += 1;
                return;
            }
            refs.sort_by_key(|r| (!r.0, r.1));
            let (_, _, m, why) = refs[0].clone();
            out.push(format!("{ind}  Player {def} refutes with {}: {why} ({} of {} replies refute, {kind}{pass})", cell_name(m as usize), refs.len(), moves.len()));
            if why.starts_with("refuted") {
                p.make(m as usize);
                self.explain_node(p, depth + 1, plies, out, gaps);
                p.undo();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failure_memo_budgets() {
        let tt = Table::with_bytes(1 << 20);
        let mut d = Dfpn::new(&tt, 1, ProveOpts::default());
        let (a, b, c) = (mix64(1), mix64(2), mix64(3));
        assert!(!d.memo_failed(a, 4000));
        // failed with budget left: skipped at any budget
        d.memo_put(a, MEMO_FOREVER);
        assert!(d.memo_failed(a, 4000) && d.memo_failed(a, 1 << 40));
        // failed on a budget of 4000: skipped up to that budget, retried with more
        d.memo_put(b, 4000);
        assert!(d.memo_failed(b, 4000) && d.memo_failed(b, 100));
        assert!(!d.memo_failed(b, 4001));
        assert!(!d.memo_failed(c, 0));
        // another replay in the same slot replaces the entry, and the old one no longer matches
        let n = 1u64 << d.memo_bits;
        let a2 = (a & (n - 1)) | (a.wrapping_add(1 << 40) & !(n - 1));
        assert_ne!(a2 >> MEMO_BUDGET_BITS, a >> MEMO_BUDGET_BITS);
        d.memo_put(a2, MEMO_FOREVER);
        assert!(d.memo_failed(a2, 4000) && !d.memo_failed(a, 4000));
        // no memo: nothing is skipped
        d.memo_bits = 0;
        assert!(!d.memo_failed(b, 100));
    }
}
