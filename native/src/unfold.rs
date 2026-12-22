//! The unfolding verifier (`dfpn-tree --verify --unfold-proofs FILE`): a position the zone-free checker does not
//! re-prove within its budget is checked as an explicit proof tree that follows the prover's moves.
//!
//! `check(q)` holds only if one of these does:
//! * (i) the attacker has won at q (five or five captures);
//! * (ii) the attacker is to move and wins at once, or the checker's own continuous-four solver wins (the same
//!   tests as the direct check in `Tree::verify_at`);
//! * (iii) the zone-free checker (`Dfpn` with `CheckOpts::opts` on the checker's own table) proves q within
//!   `unfold_nodes` MID calls;
//! * (iv) the attacker is to move, plies are left, and the hint move (below) is legal and `check` holds after it;
//! * (v) the defender is to move, plies are left, it has a legal reply, and after EVERY legal reply (no symmetry
//!   reduction, no zone) the defender has not won and `check` holds.
//!
//! The hint at an attacker node is the best move of the prover's proof of q, read from the prover's proofs files
//! (`Hints`, read-only and separate from every table a search writes), mapped from the canonical orientation to
//! q's; where the prover's files have no usable entry, the pass template's move: the best move of the defender
//! node above with the side flipped (the position the prover proved first and replayed against the replies);
//! where that is missing or illegal too, the first move of a continuous-four line found by the prover's own VCF
//! (with capture threats, as the jobs search it): the jobs end a line at such a win without storing a move, and
//! the checker's fours-only solver does not see capture wins. That solver only proposes the move, like the files.
//!
//! Soundness: what is accepted is an explicit proof tree, with one legal attacker move at every attacker node,
//! every legal reply at every defender node, and every leaf re-proved by the independent zone-free checker or won
//! at once or by continuous fours. The prover's proofs only propose attacker moves: a wrong or missing hint
//! (a damaged file, a fingerprint collision in the compact form) can only make the check fail. Nothing of the
//! prover's (zone, pass proof, table entry) is taken as a verdict, and the checker's table is its own. The depth
//! and the position cap (`unfold_max` positions per task, over it the check fails) bound the work.
use crate::board::*;
use crate::dfpn::{Dfpn, LoadOpts, NOMOVE, ProofsLoaded, RULES_FREE, RULES_TOURNAMENT, RULES_UNKNOWN, Table, table_key};
use crate::ptree::CheckOpts;
use crate::threat::{Vcf, flip_side};
use std::sync::Arc;

/// The prover's proofs as attacker move hints for the unfolding (never a verdict), in one of two forms:
/// * `Sorted` (`Hints::load`, the default): one u64 per proof, the table key's high 54 bits and the canonical
///   best move in the low 10 (`SIZE` is 625 cells), sorted. Only proofs with a best move are kept (the others
///   give no hint), 8 bytes each, and nothing is dropped: the H10 tree's file holds 180M proofs, 28.4M of them
///   with a best move, which take 227 MB, where a table needs 6 GB to hold the file.
/// * `Table` (`Hints::load_table`, `--unfold-gb`): a table loaded with `Table::load_proofs_with`, which drops
///   proofs when it is too small; also any live table (tests: the prover's own).
#[derive(Clone)]
pub enum Hints {
    Sorted(Arc<Vec<u64>>),
    Table(Arc<Table>),
}

/// the low bits of a `Hints::Sorted` word that hold the best move
const BEST_BITS: u32 = 10;
const BEST_MASK: u64 = (1 << BEST_BITS) - 1;
/// the low bits of a proof kept with no best move (`Hints::load_with`): no cell has this index
const MOVELESS: u64 = BEST_MASK;
const _: () = assert!(SIZE <= 1 << BEST_BITS, "best moves must fit in BEST_BITS");

impl std::fmt::Debug for Hints {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Hints::Sorted(v) => write!(f, "Hints({} proofs, {:.2} GB sorted)", v.len(), self.bytes() as f64 / (1u64 << 30) as f64),
            Hints::Table(_) => write!(f, "Hints({:.1} GB table)", self.bytes() as f64 / (1u64 << 30) as f64),
        }
    }
}

/// what `Hints::load` read from one proofs file
#[derive(Clone, Debug, Default)]
pub struct HintsRead {
    pub format: u8,
    /// format 3: the proof epoch recorded (any is taken: hints only), the rules byte, the header flags
    pub epoch: Option<u32>,
    pub rules: u8,
    pub flags: u8,
    /// records in the file, and the ones kept (a best move on the board; a proof without one gives no hint)
    pub records: usize,
    pub kept: usize,
}

impl std::fmt::Display for HintsRead {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let rules = match self.rules {
            RULES_FREE => "free rule",
            RULES_TOURNAMENT => "tournament rule",
            _ => "unrecorded rule",
        };
        let epoch = self.epoch.map_or("no proof epoch".to_string(), |e| format!("proof epoch {e}"));
        write!(f, "format {}, {epoch}, {rules}, flags {}: {} records, {} with a best move kept as hints", self.format, self.flags, self.records, self.kept)
    }
}

impl Hints {
    /// The proofs of `paths` in the compact sorted form. Formats 3 and 2 (`Table::save_proofs_with`'s and the
    /// one before it) are read; any proof epoch and uncertified files are taken, since the hints are only moves to
    /// try and the checker re-proves everything they lead to. A file whose size or trailer does not fit its format,
    /// or one recorded under the other rule (it would be the wrong file), is refused. The records' checksum is not
    /// recomputed (a damaged record can only give a wrong hint).
    pub fn load(paths: &[&str], tournament: bool) -> std::io::Result<(Hints, Vec<HintsRead>)> {
        Hints::load_with(paths, tournament, false)
    }

    /// `load`, and with `moveless` also the proofs without a best move, under the `MOVELESS` mark (no hint, but
    /// `stored` knows them: `--sample-walks` tells a position the prover never stored from one it proved by
    /// its continuous fours). They take memory: most proofs have no best move.
    pub fn load_with(paths: &[&str], tournament: bool, moveless: bool) -> std::io::Result<(Hints, Vec<HintsRead>)> {
        use std::io::Read;
        let invalid = |p: &str, what: String| std::io::Error::new(std::io::ErrorKind::InvalidData, format!("{p} {what}"));
        // the record layout of each file, checked before anything is read: (format, records, header)
        let mut plan = Vec::new();
        for &p in paths {
            let len = std::fs::metadata(p)?.len();
            let mut f = std::fs::File::open(p)?;
            let mut magic = [0u8; 8];
            if len >= 8 {
                f.read_exact(&mut magic)?;
            }
            if &magic == b"PNPROOF\x03" && len >= 32 && (len - 32) % 15 == 0 {
                let n = ((len - 32) / 15) as usize;
                let mut head = [0u8; 8];
                f.read_exact(&mut head)?;
                let rules = head[5];
                let want = if tournament { RULES_TOURNAMENT } else { RULES_FREE };
                if rules != RULES_UNKNOWN && rules != want {
                    return Err(invalid(p, format!("holds proofs of the {} rule, and this run uses the other: not loaded as hints", if rules == RULES_FREE { "free" } else { "tournament" })));
                }
                plan.push((3u8, n, head));
            } else if &magic == b"PNPROOF\x02" && (len - 8) % 10 == 0 {
                plan.push((2u8, ((len - 8) / 10) as usize, [0u8; 8]));
            } else {
                return Err(invalid(p, "is not a format 2 or 3 proofs file (or is truncated): not loaded as hints".into()));
            }
        }
        // grown as needed: most proofs have no best move (AND nodes, wins at once), so the record count would
        // over-reserve several times
        let mut v: Vec<u64> = Vec::new();
        let mut out = Vec::new();
        let on = &tables().on;
        for (&p, &(format, n, head)) in paths.iter().zip(&plan) {
            let rec = if format == 3 { 15 } else { 10 };
            let mut f = std::io::BufReader::with_capacity(1 << 22, std::fs::File::open(p)?);
            let mut skip = [0u8; 16];
            f.read_exact(&mut skip[..if format == 3 { 16 } else { 8 }])?;
            let mut r = HintsRead { format, records: n, ..Default::default() };
            if format == 3 {
                (r.epoch, r.flags, r.rules) = (Some(u32::from_le_bytes(head[..4].try_into().unwrap())), head[4], head[5]);
            }
            let mut buf = vec![0u8; rec << 16];
            let mut left = n;
            while left > 0 {
                let k = left.min(1 << 16);
                f.read_exact(&mut buf[..k * rec])?;
                for c in buf[..k * rec].chunks_exact(rec) {
                    let key = u64::from_le_bytes(c[..8].try_into().unwrap());
                    let best = u16::from_le_bytes(c[8..10].try_into().unwrap());
                    if best != NOMOVE && (best as usize) < SIZE && on[best as usize] {
                        v.push((key & !BEST_MASK) | best as u64);
                        r.kept += 1;
                    } else if moveless {
                        v.push((key & !BEST_MASK) | MOVELESS);
                    }
                }
                left -= k;
            }
            if format == 3 {
                let mut t = [0u8; 8];
                f.read_exact(&mut t)?;
                if u64::from_le_bytes(t) != n as u64 {
                    return Err(invalid(p, format!("has a trailer that does not match its {n} records: not loaded as hints")));
                }
            }
            out.push(r);
        }
        v.sort_unstable();
        // one word per key (two files, or two records of one key: the first is as good a hint as any; a moveless
        // record sorts after the key's moves)
        v.dedup_by(|a, b| (*a & !BEST_MASK) == (*b & !BEST_MASK));
        v.shrink_to_fit();
        Ok((Hints::Sorted(Arc::new(v)), out))
    }

    /// The spec's form (`--unfold-gb`): a table of `bytes` loaded with `Table::load_proofs_with` (any proof epoch,
    /// uncertified files taken, a file of the other rule refused). A table too small for the files drops proofs.
    /// The table holds move hints only (`LoadOpts::hints_only`: no hygiene deny; it is never saved).
    pub fn load_table(paths: &[&str], bytes: usize, tournament: bool) -> std::io::Result<(Hints, Vec<ProofsLoaded>)> {
        let t = Table::with_bytes(bytes);
        let mut out = Vec::new();
        for p in paths {
            out.push(t.load_proofs_with(p, LoadOpts { tournament: Some(tournament), any_epoch: true, assume_epoch: None, uncertified: true, hints_only: true })?);
        }
        Ok((Hints::Table(Arc::new(t)), out))
    }

    /// The best move (canonical orientation) of the proof stored under table key `key`, if there is one.
    pub fn best(&self, key: u64) -> Option<u16> {
        match self {
            Hints::Sorted(v) => {
                let k = key & !BEST_MASK;
                let i = v.partition_point(|&x| x < k);
                v.get(i).filter(|&&x| x & !BEST_MASK == k && x & BEST_MASK != MOVELESS).map(|&x| (x & BEST_MASK) as u16)
            }
            Hints::Table(t) => t.get(key).filter(|e| e.pn == 0 && e.best != NOMOVE).map(|e| e.best),
        }
    }

    /// Whether the prover's files hold a proof of the position under table key `key` (with or without a best
    /// move; the sorted form knows moveless proofs only when loaded with them).
    pub fn stored(&self, key: u64) -> bool {
        match self {
            Hints::Sorted(v) => {
                let k = key & !BEST_MASK;
                let i = v.partition_point(|&x| x < k);
                v.get(i).is_some_and(|&x| x & !BEST_MASK == k)
            }
            Hints::Table(t) => t.get(key).is_some_and(|e| e.pn == 0),
        }
    }

    /// Proofs held (the sorted form; a table does not count them).
    pub fn len(&self) -> Option<usize> {
        match self {
            Hints::Sorted(v) => Some(v.len()),
            Hints::Table(_) => None,
        }
    }

    /// Memory held.
    pub fn bytes(&self) -> usize {
        match self {
            Hints::Sorted(v) => v.len() * 8,
            Hints::Table(t) => t.bytes(),
        }
    }
}

/// The hint the prover's proofs give for `q` with `att` attacking: the best move of a proof of q, mapped from the
/// canonical orientation (the cell c with `tables().sym[q.canon_sym()][c] == best`), if it is legal in q.
pub fn hint(hints: &Hints, q: &Position, att: u8) -> Option<usize> {
    let best = hints.best(table_key(q, att))?;
    let t = tables();
    let s = q.canon_sym();
    let c = t.onboard.iter().map(|&c| c as usize).find(|&c| t.sym[s][c] == best)?;
    q.is_legal(c).then_some(c)
}

/// How a sampled walk (`Unfold::walk`) ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum WalkEnd {
    /// the attacker had won, or wins at once or by the checker's continuous fours
    Won,
    /// the zone-free checker proved the position within its budget
    Proved,
    /// the checker disproved the position: with its attacker width and depth cap that is not a refutation by
    /// itself, but every such line needs a look
    Disproved,
    /// the defender had won, or one of its replies wins at once (a hole in the prover's line)
    DefenderWon,
    /// no plies left (or no legal reply) with the position still open for the checker
    Open,
    /// no attacker move: no hint, no pass template's move, no VCF line
    NoMove,
}

/// One sampled walk: how it ended, its plies, attacker moves not from the prover's files (and the ply of the
/// first), the checker's MID calls, and the line from the start.
#[derive(Clone, Debug)]
pub struct Walk {
    pub end: WalkEnd,
    pub plies: usize,
    pub off_file: usize,
    pub first_off: Option<usize>,
    /// defender replies chosen as resisting ones (`resist`)
    pub resisted: usize,
    pub calls: u64,
    pub line: String,
}

/// One task's unfolding: the checker's df-pn and continuous-four solver (reused across the task's positions),
/// the caps, and what happened.
pub struct Unfold<'a> {
    att: u8,
    hints: &'a Hints,
    d: Dfpn<'a>,
    vcf: Vcf,
    /// the prover's continuous-four solver (capture threats on: `Vcf::new`'s defaults), as a last source of
    /// attacker moves; never a verdict
    hint_vcf: Vcf,
    /// checker budget per position, and the position cap
    nodes: u64,
    max: usize,
    /// positions examined (the cap counts these)
    pub positions: usize,
    /// the deepest ply reached below the task position
    pub deepest: usize,
    /// positions re-proved without unfolding them, or left with no plies to unfold
    pub leaves: usize,
    /// attacker moves taken from `hint_vcf` (no move in the files, no pass template's move)
    pub vcf_hints: usize,
    /// why the check failed, and where (moves from the task position)
    pub fail: Option<String>,
    path: Vec<usize>,
    /// a progress line on stderr every `progress_secs` seconds (0: none), labelled with the task
    pub progress_secs: f64,
    pub label: String,
    t0: std::time::Instant,
    last_note: f64,
}

impl<'a> Unfold<'a> {
    /// The unfolding of one task with the checker's settings `c` (`opts`, `vcf_nodes`, `unfold_nodes`,
    /// `unfold_max`) on the checker's own table `own`, with the prover's moves from `hints`.
    pub fn new(att: u8, c: &CheckOpts, own: &'a Table, hints: &'a Hints) -> Unfold<'a> {
        // hygiene: the checker's df-pn reads the infinite-board options process-wide (`ib::get`)
        assert!(!crate::ib::get().active(), "the unfolding checker does not run under infinite-board options (--near, --lattice-sym, --box, --near-p1): hygiene::refuse_ib_flags");
        Unfold {
            att,
            hints,
            d: Dfpn::new(own, att, c.opts.clone()),
            vcf: Vcf::new(c.vcf_nodes).with_capture_threats(c.opts.capture_threats).with_capture_opens(c.opts.capture_opens),
            hint_vcf: Vcf::new(c.vcf_nodes),
            nodes: c.unfold_nodes,
            max: c.unfold_max,
            positions: 0,
            deepest: 0,
            leaves: 0,
            vcf_hints: 0,
            fail: None,
            path: Vec::new(),
            progress_secs: 0.0,
            label: String::new(),
            t0: std::time::Instant::now(),
            last_note: 0.0,
        }
    }

    /// The checker's MID calls so far.
    pub fn calls(&self) -> u64 {
        self.d.stats.mid_calls
    }

    /// Whether q holds (see the module comment), with `depth` plies left below it and `tpl` the pass template's
    /// move (an attacker node's hint where the hints table has none).
    pub fn check(&mut self, q: &mut Position, depth: usize, tpl: Option<usize>) -> bool {
        self.positions += 1;
        self.deepest = self.deepest.max(self.path.len());
        if self.progress_secs > 0.0 {
            let t = self.t0.elapsed().as_secs_f64();
            if t - self.last_note >= self.progress_secs {
                self.last_note = t;
                let line = self.path.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
                eprintln!(
                    "verify: unfolding {}: {} positions, deepest {}, {} leaves, {} checker calls, {t:.0} s; now at [{line}]",
                    self.label, self.positions, self.deepest, self.leaves, self.d.stats.mid_calls
                );
            }
        }
        if self.positions > self.max {
            return self.failed("position cap");
        }
        let att = self.att;
        // (i)
        if q.winner != 0 {
            return q.winner == att || self.failed("the defender has won");
        }
        let or = q.to_move == att;
        // (ii)
        if or && (q.winning_move(att).is_some() || self.vcf.solve(q, 10).is_some()) {
            self.leaves += 1;
            return true;
        }
        // (iii)
        self.d.limit = self.d.stats.mid_calls.saturating_add(self.nodes);
        if self.d.solve(q) == Some(true) {
            self.leaves += 1;
            return true;
        }
        if depth == 0 {
            self.leaves += 1;
            return self.failed("not re-proved with no plies left");
        }
        if or {
            // (iv) the prover's move, else the pass template's, else the first move of the prover's VCF line
            let m = match hint(self.hints, q, att) {
                Some(m) => m,
                None => match tpl.filter(|&m| q.is_legal(m)) {
                    Some(m) => m,
                    None => match self.hint_vcf.solve(q, 20).and_then(|l| l.first().copied()).filter(|&m| q.is_legal(m)) {
                        Some(m) => {
                            self.vcf_hints += 1;
                            m
                        }
                        None if tpl.is_some() => return self.failed("no hint, the pass template's move is illegal here, and no VCF line"),
                        None => return self.failed("no hint and no VCF line"),
                    },
                },
            };
            self.path.push(m);
            q.make(m);
            let ok = self.check(q, depth - 1, None);
            q.undo();
            self.path.pop();
            ok
        } else {
            // (v) every legal reply, after the pass template's move is read (the side flipped)
            flip_side(q);
            let tpl = hint(self.hints, q, att);
            flip_side(q);
            let mut replies = q.legal_moves();
            if replies.is_empty() {
                return self.failed("the defender has no legal reply");
            }
            // one failing reply ends the check: first any reply that wins at once for the defender (a cheap test),
            // then the others nearest the last move first (the likeliest to fail)
            let def = 3 - att;
            for &r in &replies {
                q.make(r);
                let won = q.winner == def;
                q.undo();
                if won {
                    self.path.push(r);
                    self.failed("the defender wins at once");
                    self.path.pop();
                    return false;
                }
            }
            let last = if q.move_count > 0 { q.hist[q.move_count - 1] as usize } else { CENTER };
            replies.sort_by_key(|&r| (cheb(r, last), r));
            for r in replies {
                self.path.push(r);
                q.make(r);
                let ok = self.check(q, depth - 1, tpl);
                q.undo();
                self.path.pop();
                if !ok {
                    return false;
                }
            }
            true
        }
    }

    /// One sampled line (`dfpn-tree --verify --sample-walks N`, a sanity check of A6, not a proof; a fresh
    /// `Unfold` per walk, so walks do not share the checker's work): from q, the
    /// attacker plays the prover's move (as `check`: the files, else the pass template's move, else the prover's
    /// VCF), the defender a pseudo-random legal reply (seeded by `seed`: half the time one within Chebyshev
    /// distance 2 of the last move, else any legal reply). At every position the checker's tests run first
    /// (`check`'s (i)-(iii)); the walk ends at the first decided one, after `depth` plies, or where no attacker move
    /// is found. An attacker position off the files (`off_file`) is one the prover never stored a proof of (with
    /// `Hints::load_with(.., true)`; else also its moveless proofs): a reply its zones (or its table) left out,
    /// the case A6 takes on trust. A defender reply that wins at once is tested before the checker. q is left as it
    /// was.
    ///
    /// `resist` (0 to 1, `--walk-resist`): the share of defender nodes where the reply is a resisting one instead:
    /// one after which the attacker does not win at once or by the checker's continuous fours (up to 60 replies
    /// tried in a random order, those within distance 3 of the last move first; a random reply when none
    /// resists). Resisting replies take the walk deep into the proof, where the random ones test the zones.
    pub fn walk(&mut self, q: &mut Position, depth: usize, seed: u64, resist: f64) -> Walk {
        let att = self.att;
        let def = 3 - att;
        let mut rng = seed.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
        let mut next = move || {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };
        let mut made = 0usize;
        let mut tpl: Option<usize> = None;
        let (mut off_file, mut first_off) = (0usize, None);
        let mut resisted = 0usize;
        let calls0 = self.d.stats.mid_calls;
        let end = loop {
            self.positions += 1;
            if q.winner != 0 {
                break if q.winner == att { WalkEnd::Won } else { WalkEnd::DefenderWon };
            }
            let or = q.to_move == att;
            if or && (q.winning_move(att).is_some() || self.vcf.solve(q, 10).is_some()) {
                break WalkEnd::Won;
            }
            // a defender reply that wins at once (five, or the fifth capture): tested before the checker, whose
            // df-pn would only call the position disproved
            if !or
                && q.legal_moves().iter().any(|&r| {
                    q.make(r);
                    let w = q.winner == def;
                    q.undo();
                    w
                })
            {
                break WalkEnd::DefenderWon;
            }
            self.d.limit = self.d.stats.mid_calls.saturating_add(self.nodes);
            match self.d.solve(q) {
                Some(true) => break WalkEnd::Proved,
                Some(false) => break WalkEnd::Disproved,
                None => {}
            }
            if made >= depth {
                break WalkEnd::Open;
            }
            let m = if or {
                let m = match hint(self.hints, q, att) {
                    Some(m) => Some(m),
                    None => {
                        // counted whether or not a fallback move is found (a NoMove end is off the files too); a
                        // position the prover proved without a best move (its capture-threat VCF) is a record
                        if !self.hints.stored(table_key(q, att)) {
                            off_file += 1;
                            first_off.get_or_insert(made);
                        }
                        tpl.filter(|&m| q.is_legal(m)).or_else(|| self.hint_vcf.solve(q, 20).and_then(|l| l.first().copied()).filter(|&m| q.is_legal(m)))
                    }
                };
                tpl = None;
                match m {
                    Some(m) => m,
                    None => break WalkEnd::NoMove,
                }
            } else {
                flip_side(q);
                tpl = hint(self.hints, q, att);
                flip_side(q);
                let replies = q.legal_moves();
                if replies.is_empty() {
                    break WalkEnd::Open;
                }
                let last = if q.move_count > 0 { q.hist[q.move_count - 1] as usize } else { CENTER };
                let mut pick = None;
                if resist > 0.0 && ((next() >> 11) as f64 / (1u64 << 53) as f64) < resist {
                    let mut c = replies.clone();
                    for i in (1..c.len()).rev() {
                        let j = (next() >> 1) as usize % (i + 1);
                        c.swap(i, j);
                    }
                    c.sort_by_key(|&r| cheb(r, last) > 3);
                    for &r in c.iter().take(60) {
                        q.make(r);
                        let wins = q.winner == att || q.winning_move(att).is_some() || self.vcf.solve(q, 10).is_some();
                        q.undo();
                        if !wins {
                            pick = Some(r);
                            resisted += 1;
                            break;
                        }
                    }
                }
                match pick {
                    Some(r) => r,
                    None => {
                        let near: Vec<usize> = replies.iter().copied().filter(|&r| cheb(r, last) <= 2).collect();
                        if !near.is_empty() && next() & 1 == 0 {
                            near[(next() >> 1) as usize % near.len()]
                        } else {
                            replies[(next() >> 1) as usize % replies.len()]
                        }
                    }
                }
            };
            self.path.push(m);
            q.make(m);
            made += 1;
        };
        let line = self.path.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
        for _ in 0..made {
            q.undo();
        }
        self.path.clear();
        Walk { end, plies: made, off_file, first_off, resisted, calls: self.d.stats.mid_calls - calls0, line }
    }

    /// Records the first failure (the one every node above returns) and returns false.
    fn failed(&mut self, why: &str) -> bool {
        if self.fail.is_none() {
            let line = self.path.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
            self.fail = Some(if line.is_empty() { why.to_string() } else { format!("{why} after {line}") });
        }
        false
    }
}

/// Whether `q` holds as an explicit proof tree along the prover's moves (`Unfold::check`): `depth` plies, the
/// checker's settings `c` on its own table `own`, the prover's moves from `hints`, `tpl_hint` the pass
/// template's move (None at a task's root). `count` counts the positions examined; past `c.unfold_max` the check
/// fails (one count per task: start it at 0).
#[allow(clippy::too_many_arguments)]
pub fn check(q: &Position, att: u8, c: &CheckOpts, own: &Table, hints: &Hints, depth: usize, count: &mut usize, tpl_hint: Option<usize>) -> bool {
    let mut u = Unfold::new(att, c, own, hints);
    u.positions = *count;
    let ok = u.check(&mut q.clone(), depth, tpl_hint);
    *count = u.positions;
    ok
}
