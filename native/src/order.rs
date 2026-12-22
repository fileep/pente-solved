//! Portfolio ordering of the attacker's candidates at tree OR nodes (strategy 2026-11-30, item 1).
//!
//! `ptree::gen_cands` calls `order_cands`. Without `--or-portfolio` and `--book` the list is exactly the df-pn
//! move generator's (`base_cands`, what `gen_cands` returned before). With them, candidates come from several
//! sources at once, because no single ranking finds the winner early at every node:
//! * B, the book (`--book FILE`): moves that won before. An exact line matches by position (any symmetry, any
//!   move order); a line with `*` (any one move) matches the move list cell by cell;
//! * T: candidates whose position the table (or the rules) already proves;
//! * E, the engine-ranked list (only with `--or-engine`); X, the capture exchange: the attacker's captures and
//!   the cells where the defender would capture; S, the static list (the generator's own);
//! * a pass-win probe (`--or-probe N`, `--or-probe-nodes M`): each of the first N candidates of the provisional
//!   order (B, T, then E, X and S in turn) is made, the defender passes, and a df-pn job of at most M MID calls
//!   on the shared table tries to prove the attacker's win there. Proven in 10 calls or fewer: "forcing"; proven
//!   above that: "quiet-ok", its cost ranking the quiet moves; not proven: "dear". A pass proof found stays in
//!   the table, where the AND child's reply stage finds it.
//!
//! The final order is B, T, then a round-robin over [E, X, quiet-ok by cost, S] without duplicates (by the
//! child's canonical key); dear candidates move behind the others (stably) unless they are in B, T or X, and only
//! when at least one probe proved its pass position (when every probe is dear the order is kept: moving the
//! probed candidates, the head of every list, behind the unprobed tails would put the weakest moves first); moves
//! after which the defender wins at once go last; the list is cut to the width. With `--book` alone (no
//! `--or-portfolio`) the order is B, T, then the generator's list (engine-ranked with `--or-engine`), no probes.
//!
//! Soundness: only which legal attacker moves are listed, and their order, changes. A tree OR node is proven
//! only through a proven child (a certified job, a re-checked replay or full reply accounting below it),
//! whatever move leads there; children stay a prefix of the node's candidates. The probes are ordinary df-pn
//! jobs in the tree's job modes, so what they store in the table are ordinary proofs.
//!
//! The options are read once from the command line (`std::env::args`), not from the tree file: repeat them on
//! every resume. Tests set them with `set_for_test`.
use crate::board::*;
use crate::dfpn::{Dfpn, Table, table_key};
use crate::prove::ProveOpts;
use crate::ptree::{Prior, prior};
use crate::threat::flip_side;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, OnceLock, RwLock};

/// A probe that proves the pass position within this many MID calls marks a forcing move.
pub const FORCING_CALLS: u64 = 10;

/// The forcing threshold in force: `FORCING_CALLS`, or `--or-forcing-calls N` (lab/b1-tune). Under `--near` the
/// pass proofs get cheaper, so quiet moves whose pass proof took 11-30 calls on the board fall under 10 and are
/// classed forcing, which takes them out of the quiet-ok list (j10-N8: the winning K11 after L10 went from second
/// to ninth); a lower threshold keeps them ranked by cost.
pub fn forcing_calls() -> u64 {
    static F: OnceLock<u64> = OnceLock::new();
    *F.get_or_init(|| {
        let a: Vec<String> = std::env::args().collect();
        a.iter().position(|x| x == "--or-forcing-calls").and_then(|i| a.get(i + 1)).and_then(|v| v.parse().ok()).unwrap_or(FORCING_CALLS)
    })
}

/// `--or-forcing-four` (lab/b1-tune): a cheap pass proof marks a forcing move only when the move leaves the attacker
/// a four (the defender must answer it at once); any other proven probe is quiet-ok, ranked by its cost.
pub fn forcing_four() -> bool {
    static F: OnceLock<bool> = OnceLock::new();
    *F.get_or_init(|| std::env::args().any(|x| x == "--or-forcing-four"))
}

/// `--or-probe-clean K` (lab/b1-tune): 1, every probe is solved afresh on a private table (the shared table's proof
/// of the pass position and of its sub-positions is not used: a table proof's recorded work is that of its last
/// df-pn frame, often 1-3 calls, and under `--near` the shared table proves most sub-positions, so nearly every
/// probe looked forcing); 2, the same without `--near` (the probe measures the move on the board). 0: off. The
/// probe's own proofs stay in its private table (the AND child's reply stage proves the pass again).
pub fn probe_clean() -> u8 {
    static F: OnceLock<u8> = OnceLock::new();
    *F.get_or_init(|| {
        let a: Vec<String> = std::env::args().collect();
        a.iter().position(|x| x == "--or-probe-clean").and_then(|i| a.get(i + 1)).and_then(|v| v.parse().ok()).unwrap_or(0)
    })
}

/// The ordering options (`--or-portfolio`, `--book`, `--or-probe`, `--or-probe-nodes`).
#[derive(Clone, Debug)]
pub struct OrderOpts {
    pub portfolio: bool,
    pub book: Option<Arc<Book>>,
    /// candidates probed per call (0: none)
    pub probe: usize,
    /// MID calls per probe
    pub probe_nodes: u64,
    /// one stderr line per call (only when the ordering is active)
    pub log: bool,
}

impl Default for OrderOpts {
    fn default() -> Self {
        OrderOpts { portfolio: false, book: None, probe: 0, probe_nodes: 10_000, log: true }
    }
}

impl OrderOpts {
    /// The options on a command line. Err: a value missing or unreadable, or a book file that does not parse.
    pub fn from_args(args: &[String]) -> Result<OrderOpts, String> {
        let d = OrderOpts::default();
        let val = |k: &str| -> Result<Option<String>, String> {
            match args.iter().position(|a| a == k) {
                None => Ok(None),
                Some(i) => args.get(i + 1).cloned().map(Some).ok_or_else(|| format!("{k} needs a value")),
            }
        };
        let num = |k: &str, dv: u64| -> Result<u64, String> {
            match val(k)? {
                None => Ok(dv),
                Some(v) => v.trim().parse().map_err(|_| format!("{k} {v}: not a number")),
            }
        };
        let book = match val("--book")? {
            None => None,
            Some(p) => Some(Arc::new(Book::load(&p)?)),
        };
        Ok(OrderOpts {
            portfolio: args.iter().any(|a| a == "--or-portfolio"),
            book,
            probe: num("--or-probe", d.probe as u64)? as usize,
            probe_nodes: num("--or-probe-nodes", d.probe_nodes)?,
            log: true,
        })
    }

    /// Whether the order differs from the generator's at all.
    pub fn active(&self) -> bool {
        self.portfolio || self.book.is_some()
    }
}

static OPTS: OnceLock<RwLock<Arc<OrderOpts>>> = OnceLock::new();

fn opts_cell() -> &'static RwLock<Arc<OrderOpts>> {
    OPTS.get_or_init(|| {
        let args: Vec<String> = std::env::args().collect();
        match OrderOpts::from_args(&args) {
            Ok(o) => RwLock::new(Arc::new(o)),
            Err(e) => {
                // read at the first OR expansion, after the run has started: stop it here (its <tree>.lock file
                // stays behind and must be deleted by hand)
                eprintln!("candidate ordering: {e}");
                std::process::exit(2);
            }
        }
    })
}

/// The options in force: the command line's, or the last `set_for_test`.
pub fn opts() -> Arc<OrderOpts> {
    opts_cell().read().unwrap().clone()
}

/// Replaces the options (tests; every later `gen_cands` uses them).
pub fn set_for_test(o: OrderOpts) {
    *opts_cell().write().unwrap() = Arc::new(o);
}

static PROBE_CALLS: AtomicU64 = AtomicU64::new(0);

/// MID calls spent by probes in this process so far.
pub fn probe_calls() -> u64 {
    PROBE_CALLS.load(Relaxed)
}

/// A book of attacker moves: text lines `MOVES => M1 [M2 ...]`, `#` starting a comment. MOVES is the move list
/// from the empty board, `*` standing for any one move.
#[derive(Debug)]
pub struct Book {
    lines: Vec<BookLine>,
    /// per rule (0 free, 1 tournament), per line: an exact line's canonical key, side to move and hints in the
    /// canonical orientation (None: a wildcard line, or one that is illegal under the rule); built on first use
    exact: [OnceLock<Vec<Option<(u64, u8, Vec<u16>)>>>; 2],
}

#[derive(Clone, Debug)]
struct BookLine {
    /// None: `*`
    moves: Vec<Option<u16>>,
    hints: Vec<u16>,
    /// line number in the file (1-based), for messages
    at: usize,
}

impl Book {
    pub fn parse(text: &str) -> Result<Book, String> {
        let mut lines = Vec::new();
        for (k, raw) in text.lines().enumerate() {
            let l = raw.split('#').next().unwrap_or("").trim();
            if l.is_empty() {
                continue;
            }
            let at = |what: &str| format!("book line {}: {what}: {raw}", k + 1);
            let (lhs, rhs) = l.split_once("=>").ok_or_else(|| at("no \"=>\""))?;
            let cell = |s: &str| parse_cell(s).map(|c| c as u16).ok_or_else(|| at(&format!("bad cell {s}")));
            let mut moves = Vec::new();
            for s in lhs.split(|c: char| c.is_whitespace() || c == ',').filter(|s| !s.is_empty()) {
                moves.push(if s == "*" { None } else { Some(cell(s)?) });
            }
            let mut hints = Vec::new();
            for s in rhs.split(|c: char| c.is_whitespace() || c == ',').filter(|s| !s.is_empty()) {
                hints.push(cell(s)?);
            }
            if hints.is_empty() {
                return Err(at("no move after \"=>\""));
            }
            lines.push(BookLine { moves, hints, at: k + 1 });
        }
        Ok(Book { lines, exact: [OnceLock::new(), OnceLock::new()] })
    }

    pub fn load(path: &str) -> Result<Book, String> {
        let text = std::fs::read_to_string(path).map_err(|e| format!("--book {path}: {e}"))?;
        Book::parse(&text).map_err(|e| format!("--book {path}: {e}"))
    }

    /// lines in the book
    pub fn len(&self) -> usize {
        self.lines.len()
    }

    pub fn is_empty(&self) -> bool {
        self.lines.is_empty()
    }

    fn exact(&self, tournament: bool) -> &Vec<Option<(u64, u8, Vec<u16>)>> {
        self.exact[tournament as usize].get_or_init(|| {
            let t = tables();
            self.lines
                .iter()
                .map(|l| {
                    let mv: Option<Vec<usize>> = l.moves.iter().map(|m| m.map(|c| c as usize)).collect();
                    let p = match Position::from_moves(&mv?, tournament) {
                        Ok(p) => p,
                        Err(e) => {
                            // a line no game reaches under this rule matches nothing: say so once
                            eprintln!("book line {}: {e} under the {} rule; the line is ignored", l.at, if tournament { "tournament" } else { "free" });
                            return None;
                        }
                    };
                    let s = p.canon_sym();
                    Some((p.canon_key(), p.to_move, l.hints.iter().map(|&h| t.sym[s][h as usize]).collect()))
                })
                .collect()
        })
    }

    /// The book's moves at `pos`, in file order, legal ones only, without repeats.
    pub fn hints(&self, pos: &Position) -> Vec<u16> {
        let t = tables();
        let ex = self.exact(pos.tournament);
        let (key, cs) = (pos.canon_key(), pos.canon_sym());
        let hist = pos.moves();
        // a wildcard line is a game line, Player 1 moving first: it matches only a position whose side to move
        // agrees with its move count (not one under a pass, where `flip_side` changed the side but not the moves)
        let parity_ok = pos.to_move == if hist.len() % 2 == 0 { 1 } else { 2 };
        let mut out: Vec<u16> = Vec::new();
        let add = |c: u16, out: &mut Vec<u16>| {
            if pos.is_legal(c as usize) && !out.contains(&c) {
                out.push(c);
            }
        };
        for (l, e) in self.lines.iter().zip(ex) {
            if l.moves.iter().any(Option::is_none) {
                // a wildcard line: the move list, cell by cell
                if parity_ok && l.moves.len() == hist.len() && l.moves.iter().zip(&hist).all(|(m, &h)| m.is_none_or(|m| m as usize == h)) {
                    for &h in &l.hints {
                        add(h, &mut out);
                    }
                }
            } else if let Some((k, side, hs)) = e {
                if *k == key && *side == pos.to_move {
                    // the cell this position's canonical symmetry maps onto the book's canonical hint
                    for &ch in hs {
                        if let Some(&c) = t.onboard.iter().find(|&&c| t.sym[cs][c as usize] == ch) {
                            add(c, &mut out);
                        }
                    }
                }
            }
        }
        out
    }
}

/// The attacker's candidates from the df-pn move generator at width `width` (must-defend zones, hidden threats
/// and forced replies included), engine-ranked with `engine`: the list `gen_cands` always gave.
pub fn base_cands(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool) -> Vec<u16> {
    let mut o = job.clone();
    o.attacker_width = width.max(1);
    o.widen_step = 0;
    o.root_moves.clear();
    if engine {
        o.engine_plies = o.engine_plies.max(2);
    }
    let mut d = Dfpn::new(tt, att, o);
    let mut q = pos.clone();
    d.root_replies(&mut q)
}

/// What the pass-win probe found for a candidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// the pass position proven within `FORCING_CALLS`
    Forcing,
    /// proven above that, at this cost (MID calls, or the table proof's recorded work)
    QuietOk(u64),
    /// not proven within the probe's budget
    Dear,
}

impl Class {
    fn name(&self) -> String {
        match self {
            Class::Forcing => "forcing".to_string(),
            Class::QuietOk(pc) => format!("quiet-ok({pc})"),
            Class::Dear => "dear".to_string(),
        }
    }
}

/// The portfolio's lists and probes for one call, and the order made from them.
#[derive(Clone, Debug, Default)]
pub struct Ordered {
    pub order: Vec<u16>,
    pub book: Vec<u16>,
    pub table: Vec<u16>,
    pub engine: Vec<u16>,
    pub exchange: Vec<u16>,
    pub stat: Vec<u16>,
    /// (move, class, MID calls spent: 0 when the table already held the pass proof)
    pub probes: Vec<(u16, Class, u64)>,
    pub probe_calls: u64,
    /// candidates after which the defender wins at once (put last)
    pub lost: usize,
}

/// The pass-win probe of candidate `m`: the defender passes after it, and a df-pn job of at most `nodes` MID
/// calls on the shared table tries to prove the attacker's win. A pass position the table already proves is
/// classed by the proof's recorded work (re-solving it would take one call and look forcing); a proof seeded
/// from an older proofs file without recorded work carries 2^20 there, so it ranks behind the measured quiet
/// moves.
pub fn probe(tt: &Table, pos: &Position, m: u16, att: u8, job: &ProveOpts, nodes: u64) -> (Class, u64) {
    let mut q = pos.clone();
    q.make(m as usize);
    let four = !forcing_four() || q.n4(att) > 0;
    flip_side(&mut q);
    let class = |proven: bool, pc: u64| if !proven { Class::Dear } else if pc <= forcing_calls() && four { Class::Forcing } else { Class::QuietOk(pc) };
    let clean = probe_clean();
    if clean == 0 {
        if let Some(e) = tt.get(table_key(&q, att)) {
            if e.pn == 0 {
                return (class(true, e.work as u64), 0);
            }
        }
    }
    let private;
    let table: &Table = if clean > 0 {
        private = Table::with_bytes(32 << 20);
        &private
    } else {
        tt
    };
    let prev = (clean >= 2).then(|| crate::ib::set_board(true));
    let mut d = Dfpn::new(table, att, job.clone());
    d.limit = nodes;
    let r = d.solve(&mut q);
    let calls = d.stats.mid_calls;
    if let Some(p) = prev {
        crate::ib::set_board(p);
    }
    (class(r == Some(true), calls), calls)
}

/// The portfolio order of the attacker's candidates at `pos` (attacker to move): see the module notes.
pub fn order_cands(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool) -> Vec<u16> {
    let o = opts();
    #[allow(unused_mut)]
    let mut r = order_cands_with(tt, pos, att, job, width, engine, &o);
    // lab (G1, cargo feature labels): `--oracle-tree` puts run 1's proven child first
    #[cfg(feature = "labels")]
    crate::dfpn::labels::tree_order(pos, att, &mut r);
    r
}

/// `order_cands` with the options given.
pub fn order_cands_with(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool, o: &OrderOpts) -> Vec<u16> {
    if !o.active() {
        return base_cands(tt, pos, att, job, width, engine);
    }
    let r = portfolio(tt, pos, att, job, width, engine, o);
    if o.log {
        eprintln!("{}", log_line(pos, &r));
    }
    r.order
}

struct Cand {
    m: u16,
    key: u64,
    prior: Prior,
    class: Option<Class>,
}

/// The index of `m`'s class (its child's canonical key) in `cs`, added if new.
fn cand_index(cs: &mut Vec<Cand>, q: &mut Position, m: u16, tt: &Table, att: u8, jw: u8) -> usize {
    q.make(m as usize);
    let key = q.tkey();
    let i = match cs.iter().position(|c| c.key == key) {
        Some(i) => i,
        None => {
            cs.push(Cand { m, key, prior: prior(tt, q, att, jw), class: None });
            cs.len() - 1
        }
    };
    q.undo();
    i
}

fn list(cs: &mut Vec<Cand>, q: &mut Position, moves: &[u16], tt: &Table, att: u8, jw: u8) -> Vec<usize> {
    let mut v: Vec<usize> = Vec::with_capacity(moves.len());
    for &m in moves {
        let i = cand_index(cs, q, m, tt, att, jw);
        if !v.contains(&i) {
            v.push(i);
        }
    }
    v
}

/// Appends to `out` each list's next candidate not taken yet, list by list, until every list is used up.
fn round_robin(lists: &[&[usize]], taken: &mut [bool], out: &mut Vec<usize>) {
    let mut at = vec![0usize; lists.len()];
    loop {
        let mut any = false;
        for (k, l) in lists.iter().enumerate() {
            while at[k] < l.len() && taken[l[at[k]]] {
                at[k] += 1;
            }
            if at[k] < l.len() {
                let i = l[at[k]];
                taken[i] = true;
                out.push(i);
                at[k] += 1;
                any = true;
            }
        }
        if !any {
            break;
        }
    }
}

fn take(v: &[usize], taken: &mut [bool], out: &mut Vec<usize>) {
    for &i in v {
        if !taken[i] {
            taken[i] = true;
            out.push(i);
        }
    }
}

/// The portfolio's lists, probes and order (`order_cands_with` without the log line).
pub fn portfolio(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool, o: &OrderOpts) -> Ordered {
    let jw = job.attacker_width.min(254) as u8;
    let mut cs: Vec<Cand> = Vec::new();
    let mut q = pos.clone();
    let mut book_moves = o.book.as_ref().map_or(Vec::new(), |b| b.hints(pos));
    // `--near-p1` (A1c): the book's moves do not come from the df-pn generator (whose lists `ib_filter` restricts)
    if let Some(f) = crate::ib::NearP1::at(pos) {
        f.retain(pos, &mut book_moves);
    }
    let b = list(&mut cs, &mut q, &book_moves, tt, att, jw);
    let (e_moves, s_moves) = if o.portfolio {
        (if engine { base_cands(tt, pos, att, job, width, true) } else { Vec::new() }, base_cands(tt, pos, att, job, width, false))
    } else {
        // the book alone: the generator's list as it is
        (Vec::new(), base_cands(tt, pos, att, job, width, engine))
    };
    let e = list(&mut cs, &mut q, &e_moves, tt, att, jw);
    // the exchange: the attacker's captures, then the cells where the defender would capture
    let mut x_moves: Vec<u16> = Vec::new();
    let mut own: Vec<u16> = Vec::new();
    if o.portfolio {
        pos.capture_moves(att, &mut own);
        let mut theirs: Vec<u16> = Vec::new();
        pos.capture_moves(3 - att, &mut theirs);
        for &c in own.iter().chain(&theirs) {
            if pos.is_legal(c as usize) && !x_moves.contains(&c) {
                x_moves.push(c);
            }
        }
    }
    let x_idx: Vec<usize> = x_moves.iter().map(|&m| cand_index(&mut cs, &mut q, m, tt, att, jw)).collect();
    let s = list(&mut cs, &mut q, &s_moves, tt, att, jw);
    // the exchange order: no defender capture after the move first, then the attacker's captures, then static rank
    let mut x: Vec<(u8, u8, usize, usize)> = Vec::with_capacity(x_moves.len());
    for (&m, &i) in x_moves.iter().zip(&x_idx) {
        if x.iter().any(|z| z.3 == i) {
            continue;
        }
        q.make(m as usize);
        let theirs_after = q.find_capture(3 - att).is_some();
        q.undo();
        let srank = s.iter().position(|&j| j == i).unwrap_or(usize::MAX);
        x.push((theirs_after as u8, !own.contains(&m) as u8, srank, i));
    }
    x.sort_by_key(|z| (z.0, z.1, z.2));
    let x: Vec<usize> = x.into_iter().map(|z| z.3).collect();
    let n = cs.len();
    let in_t: Vec<bool> = cs.iter().map(|c| matches!(c.prior, Prior::Proven(_))).collect();
    let lost: Vec<bool> = cs.iter().map(|c| matches!(c.prior, Prior::Disproved)).collect();
    let t: Vec<usize> = (0..n).filter(|&i| in_t[i]).collect();
    let mut r = Ordered::default();
    let mut order: Vec<usize> = Vec::with_capacity(n);
    if o.portfolio {
        // the provisional order, for the probes
        let mut taken = vec![false; n];
        let mut prov = Vec::with_capacity(n);
        take(&b, &mut taken, &mut prov);
        take(&t, &mut taken, &mut prov);
        round_robin(&[&e, &x, &s], &mut taken, &mut prov);
        let mut probed = 0;
        for &i in &prov {
            if probed >= o.probe {
                break;
            }
            if in_t[i] || lost[i] {
                continue;
            }
            let (c, calls) = probe(tt, pos, cs[i].m, att, job, o.probe_nodes);
            cs[i].class = Some(c);
            r.probes.push((cs[i].m, c, calls));
            r.probe_calls += calls;
            probed += 1;
        }
        PROBE_CALLS.fetch_add(r.probe_calls, Relaxed);
        // quiet-ok by cost (ties in the provisional order)
        let mut qk: Vec<(u64, usize)> = prov.iter().filter_map(|&i| if let Some(Class::QuietOk(pc)) = cs[i].class { Some((pc, i)) } else { None }).collect();
        qk.sort_by_key(|z| z.0);
        let qo: Vec<usize> = qk.into_iter().map(|z| z.1).collect();
        let mut taken = vec![false; n];
        take(&b, &mut taken, &mut order);
        take(&t, &mut taken, &mut order);
        round_robin(&[&e, &x, &qo, &s], &mut taken, &mut order);
    } else {
        let mut taken = vec![false; n];
        take(&b, &mut taken, &mut order);
        take(&t, &mut taken, &mut order);
        take(&s, &mut taken, &mut order);
    }
    // dear candidates behind the others unless book, table or exchange; moves that lose at once last. Only when
    // some probe proved its pass position: when none did (a quiet position, such as K10 J11, where no move wins
    // after a pass within the cap), the classes tell the candidates nothing apart, and moving the probed ones (the
    // head of every list) behind the unprobed ones (their tails) would put the weakest moves first
    let informative = r.probes.iter().any(|p| p.1 != Class::Dear);
    let dear = |i: usize| informative && cs[i].class == Some(Class::Dear) && !b.contains(&i) && !in_t[i] && !x.contains(&i);
    let mut fin: Vec<usize> = order.iter().copied().filter(|&i| !lost[i] && !dear(i)).collect();
    fin.extend(order.iter().copied().filter(|&i| !lost[i] && dear(i)));
    fin.extend(order.iter().copied().filter(|&i| lost[i]));
    r.lost = lost.iter().filter(|&&l| l).count();
    fin.truncate(width.max(1));
    let mv = |v: &[usize]| v.iter().map(|&i| cs[i].m).collect::<Vec<u16>>();
    r.order = mv(&fin);
    r.book = mv(&b);
    r.table = mv(&t);
    r.engine = mv(&e);
    r.exchange = mv(&x);
    r.stat = mv(&s);
    r
}

/// The stderr line of one call: the position, the list sizes, the probe table and the order.
pub fn log_line(pos: &Position, r: &Ordered) -> String {
    let names = |v: &[u16]| v.iter().map(|&m| cell_name(m as usize)).collect::<Vec<_>>().join(" ");
    let line: Vec<String> = pos.moves().iter().map(|&m| cell_name(m)).collect();
    let probes: Vec<String> = r.probes.iter().map(|(m, c, k)| format!("{} {} {k}", cell_name(*m as usize), c.name())).collect();
    format!(
        "order [{}]: book {} table {} engine {} exchange {} static {}{}; probes: {}; probe calls {} (process total {}); order: {}",
        line.join(" "),
        names(&r.book),
        names(&r.table),
        r.engine.len(),
        r.exchange.len(),
        r.stat.len(),
        if r.lost > 0 { format!(", {} losing at once", r.lost) } else { String::new() },
        if probes.is_empty() { "-".to_string() } else { probes.join(", ") },
        r.probe_calls,
        probe_calls(),
        names(&r.order)
    )
}
