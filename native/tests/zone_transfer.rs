//! The transfer lemma of `dfpn/zone.rs`: a proof found in a template position P also wins Q = P plus defender
//! stones whose shadows (the cells of their five-windows and capture patterns) meet neither another stone nor the
//! proof's zone.
//!
//! The check here is independent of the relevance zones: it walks the template's proof from the table in P and Q
//! side by side and gives the defender, at every defender node, **every legal move** of Q. A move whose template
//! child is proven in the table follows that child; any other move must leave the attacker an immediate win or a
//! continuous-four win found by an unrestricted VCF search in Q (`Vcf::solve`, no zones; sound: the defender
//! gets every block and capture). Leaves the template proved by continuous fours are solved again in Q the same
//! way. A broken transfer is a defender win at once, a template move unavailable in Q, or a continuous four that
//! wins in the template but not in Q (the lemma says it plays out the same). An open leaf (no continuous four in Q
//! nor in the template, and an independent zone-free df-pn search does not settle it) fails the tests too: it is
//! a transfer nothing confirmed. A check that runs out of its budget of VCF searches is counted, and the tests
//! bound their share.
//!
//! Two sources of (template, real) pairs: random proven positions with every far cell chosen as an extra defender
//! stone (the lemma fuzz), and the transfers df-pn itself made in its searches (`Dfpn::transfer_log`), sampled by
//! where they were made (pass stage, replay attacker node, replay defender node), by one or more extra stones,
//! and by whether the template was itself proven by transfer.
//! A third test is `dfpn_sound`'s: every reply to the first move of quiet proofs found with transfers on,
//! confirmed by a zone-free checker.
use pente_core::board::*;
use pente_core::dfpn::zone::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;
use std::collections::HashSet;

fn actual(p: &Position, m: u16) -> u16 {
    if m == NOMOVE {
        m
    } else {
        let t = tables();
        t.sym[t.sym_inv[p.canon_sym()]][m as usize]
    }
}

#[derive(Default, Debug)]
struct Tally {
    checked: usize,
    confirmed: usize,
    /// transfers with a leaf neither a continuous four nor the zone-free search settled
    open: usize,
    /// transfers whose check ran out of its budget of VCF searches
    budget: usize,
    broken: Vec<String>,
    /// df-pn's transfers: made, and checked, by `TransferLog::class`
    made: [u64; 12],
    classes: [usize; 12],
    /// RZS: checked transfers from a zone with a quiet layer, and those confirmed
    layered: usize,
    layered_ok: usize,
}

impl Tally {
    fn add(&mut self, t: Tally) {
        self.checked += t.checked;
        self.confirmed += t.confirmed;
        self.open += t.open;
        self.budget += t.budget;
        self.broken.extend(t.broken);
        for k in 0..12 {
            self.made[k] += t.made[k];
            self.classes[k] += t.classes[k];
        }
        self.layered += t.layered;
        self.layered_ok += t.layered_ok;
    }
    /// every kind of transfer df-pn made was checked at least once
    fn assert_classes(&self) {
        for k in 0..12 {
            assert!(self.made[k] == 0 || self.classes[k] > 0, "class {k} made {} times, never checked", self.made[k]);
        }
    }
    /// every transfer confirmed or beyond the budget, at most `max_budget_pct` percent of them beyond it
    fn assert_sound(&self, max_budget_pct: usize) {
        assert!(self.broken.is_empty(), "{:?}", self.broken);
        assert_eq!(self.open, 0, "transfers with a leaf nothing settled");
        assert!(self.budget * 100 <= self.checked * max_budget_pct, "{} of {} checks beyond the budget", self.budget, self.checked);
    }
}

/// The zone-free check of one transfer (module docs).
struct Checker<'a, 't> {
    d: &'a Dfpn<'t>,
    att: u8,
    vcf: Vcf,
    seen: HashSet<(u64, u64)>,
    vcf_calls: u64,
    max_calls: u64,
    open: usize,
    out_of_budget: bool,
    broken: Vec<String>,
    fallback_tt: &'a Table,
    /// positions proven by transfer, and their templates
    sources: Option<&'a std::collections::HashMap<u64, Box<Position>>>,
}

impl<'a, 't> Checker<'a, 't> {
    fn proven(&self, p: &Position) -> bool {
        p.winner == self.att || p.winning_move(self.att).is_some() || self.d.entry(p).is_some_and(|e| e.pn == 0 && e.width != LOADED)
    }

    /// Some(true): the attacker (to move) wins at once or by continuous fours; Some(false): it does not within
    /// 12 moves; None: out of budget.
    fn vcf_win(&mut self, q: &mut Position) -> Option<bool> {
        if q.winner != 0 {
            return Some(q.winner == self.att);
        }
        if q.winning_move(self.att).is_some() {
            return Some(true);
        }
        self.vcf_calls += 1;
        self.vcf.limit = 400_000;
        let r = self.vcf.solve(q, 12);
        if r.is_some() {
            Some(true)
        } else if self.vcf.nodes > self.vcf.limit {
            None
        } else {
            Some(false)
        }
    }

    fn brk(&mut self, q: &Position, what: &str) {
        let mv: Vec<String> = q.moves().iter().map(|&c| cell_name(c)).collect();
        self.broken.push(format!("{what}: {}", mv.join(" ")));
    }

    /// A leaf of the check: the attacker to move in `q`, `p` the template's counterpart if any.
    fn leaf(&mut self, q: &mut Position, p: Option<&mut Position>) -> bool {
        let qv = self.vcf_win(q);
        if qv == Some(true) {
            return true;
        }
        let tmpl_vcf = match p {
            Some(p) => self.vcf_win(p) == Some(true),
            None => false,
        };
        // an independent zone-free search
        let o = ProveOpts { attacker_width: 8, max_depth: 60, pass_proofs: false, simulate: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
        let mut c = Dfpn::new(self.fallback_tt, self.att, o);
        c.limit = 50_000;
        let mut qq = q.clone();
        let won = c.solve(&mut qq) == Some(true);
        if tmpl_vcf && qv == Some(false) {
            self.brk(q, if won { "continuous four wins in the template, not here (a zone-free search still wins)" } else { "continuous four wins in the template, not here" });
            return false;
        }
        if !won {
            self.open += 1;
        }
        won
    }

    fn att_node(&mut self, q: &mut Position, p: &mut Position) -> bool {
        let att = self.att;
        if q.winner != 0 {
            if q.winner != att {
                self.brk(q, "the defender has won");
            }
            return q.winner == att;
        }
        if q.winning_move(att).is_some() {
            return true;
        }
        if self.vcf_calls > self.max_calls {
            self.out_of_budget = true;
            return false;
        }
        if self.seen.contains(&(q.keys[0], p.keys[0])) {
            return true;
        }
        // a template node proven by transfer has no tree of its own in the table: follow its own template's
        if let Some(src) = self.sources.and_then(|s| s.get(&p.keys[0])) {
            let mut t0 = (**src).clone();
            return self.att_node(q, &mut t0);
        }
        let r = match self.d.entry(p).filter(|e| e.pn == 0 && e.width != LOADED) {
            // proven by transfer from a template the log did not keep: a leaf
            Some(e) if e.width == TRANSFERRED => self.leaf(q, None),
            None => {
                if p.winner == att || p.winning_move(att).is_some() {
                    self.brk(q, "the template wins at once, this position does not");
                    false
                } else {
                    self.leaf(q, None)
                }
            }
            Some(e) => {
                let b = actual(p, e.best);
                if b == NOMOVE {
                    self.leaf(q, Some(p))
                } else if q.board[b as usize] != EMPTY || !q.is_legal(b as usize) {
                    self.brk(q, &format!("template move {} unavailable", cell_name(b as usize)));
                    false
                } else {
                    q.make(b as usize);
                    p.make(b as usize);
                    let r = self.def_node(q, p);
                    p.undo();
                    q.undo();
                    r
                }
            }
        };
        if r {
            self.seen.insert((q.keys[0], p.keys[0]));
        }
        r
    }

    /// Every legal defender move of `q`.
    fn def_node(&mut self, q: &mut Position, p: &mut Position) -> bool {
        let att = self.att;
        let def = 3 - att;
        if q.winner != 0 {
            if q.winner != att {
                self.brk(q, "the defender has won");
            }
            return q.winner == att;
        }
        if q.winning_move(def).is_some() {
            self.brk(q, "the defender wins at once");
            return false;
        }
        let mut all = true;
        for m in q.legal_moves() {
            q.make(m);
            let r = if q.winner == def {
                self.brk(q, "the defender's move wins");
                false
            } else if q.winner == att || q.winning_move(att).is_some() {
                true
            } else if p.board[m] == EMPTY && p.is_legal(m) {
                p.make(m);
                let r = if self.proven(p) { self.att_node(q, p) } else { self.leaf(q, Some(p)) };
                p.undo();
                r
            } else {
                self.leaf(q, None)
            };
            q.undo();
            all &= r;
            if !self.broken.is_empty() {
                return false;
            }
        }
        all
    }
}

/// Checks `q` against template `p` (both attacker to move, `p` proven in `d`'s table) zone-free.
fn check(d: &Dfpn, q: &Position, p: &Position, tally: &mut Tally, max_calls: u64, sources: Option<&std::collections::HashMap<u64, Box<Position>>>) {
    let ft = Table::with_bytes(16 << 20);
    let mut c = Checker { d, att: d.attacker(), vcf: Vcf::with_bits(400_000, 18).with_capture_threats(false), seen: HashSet::new(), vcf_calls: 0, max_calls, open: 0, out_of_budget: false, broken: Vec::new(), fallback_tt: &ft, sources };
    let (mut q, mut p) = (q.clone(), p.clone());
    let ok = c.att_node(&mut q, &mut p);
    tally.checked += 1;
    if ok {
        tally.confirmed += 1;
    }
    if c.out_of_budget {
        tally.budget += 1;
    } else {
        tally.open += c.open.min(1);
    }
    if let Some(b) = c.broken.first() {
        let tm: Vec<String> = p.moves().iter().map(|&x| cell_name(x)).collect();
        tally.broken.push(format!("{b} (template {})", tm.join(" ")));
    }
}

/// Random middle-game positions (tournament rule, moves next to stones), attacker to move, game not over.
fn random_position(rng: &mut Rng, g: usize) -> Option<Position> {
    let mut p = Position::new(true);
    while p.winner == 0 && p.move_count < 12 + (g % 14) {
        let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
        p.make(near[rng.below(near.len())]);
    }
    if p.winner != 0 || p.winning_move(p.to_move).is_some() || p.n4(3 - p.to_move) > 0 {
        return None;
    }
    Some(p)
}

fn prove_opts(transfer: u8) -> ProveOpts {
    ProveOpts { attacker_width: 6, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, zone_transfer: transfer, ..Default::default() }
}

/// The far cells of `p` for zone `z` (each alone as an extra defender stone satisfies the lemma's conditions,
/// `relaxed`, or the strict one), nearest to the stones first.
fn far_cells(p: &Position, z: &Zone, relaxed: bool) -> Vec<usize> {
    let def = 3 - p.to_move;
    let mut v: Vec<(i32, usize)> = Vec::new();
    for c in p.legal_moves() {
        let mut q = p.clone();
        flip_side(&mut q);
        q.make(c);
        if q.winner != 0 || !transfers(&q, p, def, z, relaxed) {
            continue;
        }
        let dist = (0..p.n_stones).map(|i| cheb(p.stones[i] as usize, c)).min().unwrap_or(99);
        v.push((dist, c));
    }
    v.sort();
    v.into_iter().map(|x| x.1).collect()
}

/// The lemma fuzz: random positions df-pn proves with a tactical proof, plus one or two far defender stones
/// (the nearest far cells, and a pair).
fn lemma_fuzz(games: usize, seed: u64, per: usize, relaxed: bool, max_calls: u64) -> (Tally, usize) {
    let tt = Table::with_bytes(256 << 20);
    let mut rng = Rng(seed);
    let mut t = Tally::default();
    let (mut zones, mut cells_total) = (0usize, 0u32);
    for g in 0..games {
        let Some(mut p) = random_position(&mut rng, g) else { continue };
        let att = p.to_move;
        let mut d = Dfpn::new(&tt, att, prove_opts(0));
        d.limit = 30_000;
        if d.solve(&mut p) != Some(true) {
            continue;
        }
        let Some(z) = d.proof_zone(&mut p, 0).map(|r| r.zone()) else { continue };
        zones += 1;
        cells_total += z.size();
        let far = far_cells(&p, &z, relaxed);
        let mut qs: Vec<Position> = Vec::new();
        for &f in far.iter().take(per) {
            let mut q = p.clone();
            flip_side(&mut q);
            q.make(f);
            qs.push(q);
        }
        // two far stones: the nearest one and the nearest that is far from it too
        if let Some(&f1) = far.first() {
            for &f2 in far.iter().skip(1) {
                let mut q = p.clone();
                flip_side(&mut q);
                q.make(f1);
                flip_side(&mut q);
                q.make(f2);
                if q.winner == 0 && transfers(&q, &p, 3 - att, &z, relaxed) {
                    qs.push(q);
                    break;
                }
            }
        }
        for q in &qs {
            check(&d, q, &p, &mut t, max_calls, None);
        }
    }
    eprintln!("lemma fuzz: {zones} tactical proofs (zone {:.1} cells on average)", cells_total as f64 / zones.max(1) as f64);
    (t, zones)
}

/// Transfers df-pn made itself while proving random positions with transfers on: from each search, one transfer
/// of each class (`TransferLog::class`) its log holds. Past `max_checks`, only classes not checked yet are
/// sampled, and the games stop once every class made so far was checked.
fn logged_transfers(games: usize, seed: u64, max_checks: usize, level: u8, max_calls: u64) -> Tally {
    let mut rng = Rng(seed);
    let ps: Vec<Position> = (0..games).filter_map(|g| random_position(&mut rng, g)).collect();
    logged_from(&ps, &prove_opts(level), 60_000, 1, max_checks, max_calls)
}

/// `logged_transfers` for searches of the given positions with options `o`, `limit` MID calls each, up to
/// `per_class` transfers of each class per search (spread over those kept).
fn logged_from(ps: &[Position], o: &ProveOpts, limit: u64, per_class: usize, max_checks: usize, max_calls: u64) -> Tally {
    let tt = Table::with_bytes(512 << 20);
    let mut t = Tally::default();
    for p in ps {
        // enough checks, and every class made so far checked
        if t.checked >= max_checks && (0..12).all(|k| t.made[k] == 0 || t.classes[k] > 0) {
            break;
        }
        let mut p = p.clone();
        let att = p.to_move;
        let mut d = Dfpn::new(&tt, att, o.clone());
        d.limit = limit;
        // with RZS, more pairs kept: those from zones with a quiet layer are checked as well (below)
        d.transfer_log = Some(TransferLog { max_pairs: if o.rzs > 0 { 400 } else { 40 }, max_sources: 20_000, ..Default::default() });
        let _ = d.solve(&mut p);
        let log = d.transfer_log.take().unwrap();
        for k in 0..12 {
            t.made[k] += log.made[k];
        }
        for k in 0..12 {
            if t.checked >= max_checks && t.classes[k] > 0 {
                continue;
            }
            let of: Vec<&LoggedTransfer> = log.pairs.iter().filter(|x| TransferLog::class(x.site, x.stones, x.chained) == k).collect();
            // spread over those kept (one: the middle one)
            let n = of.len().min(per_class);
            for i in 0..n {
                let x = of[(2 * i + 1) * of.len() / (2 * n)];
                let ok0 = t.confirmed;
                check(&d, &x.real, &x.template, &mut t, max_calls, Some(&log.sources));
                t.classes[k] += 1;
                if x.layers > 0 {
                    t.layered += 1;
                    t.layered_ok += t.confirmed - ok0;
                }
            }
        }
        // RZS: up to `per_class` transfers from zones with a quiet layer, spread over those kept
        let of: Vec<&LoggedTransfer> = log.pairs.iter().filter(|x| x.layers > 0).collect();
        let n = of.len().min(per_class);
        for i in 0..n {
            let x = of[(2 * i + 1) * of.len() / (2 * n)];
            let ok0 = t.confirmed;
            check(&d, &x.real, &x.template, &mut t, max_calls, Some(&log.sources));
            t.layered += 1;
            t.layered_ok += t.confirmed - ok0;
        }
    }
    // a transfer marks the table before its proof is stored, so the table's proofs files record proof transfer
    assert!(t.made.iter().all(|&x| x == 0) || tt.uncertified() & PROOFS_TRANSFER != 0, "transfers made, the table not marked");
    t
}

const SITES: [&str; 3] = ["pass stage", "replay attacker node", "replay defender node"];

fn report(name: &str, t: &Tally) {
    eprintln!("{name}: {} transfers checked zone-free, {} confirmed, {} with open leaves, {} beyond the check's budget, {} broken", t.checked, t.confirmed, t.open, t.budget, t.broken.len());
    if t.made.iter().any(|&x| x > 0) {
        let mut v = Vec::new();
        for k in 0..12 {
            if t.made[k] > 0 {
                v.push(format!("{}, {} stone{}{}: {} made, {} checked", SITES[k / 4], if k & 2 != 0 { "2+" } else { "1" }, if k & 2 != 0 { "s" } else { "" }, if k & 1 != 0 { ", chained" } else { "" }, t.made[k], t.classes[k]));
            }
        }
        eprintln!("  by class: {}", v.join("; "));
    }
    if t.layered > 0 {
        eprintln!("  from zones with a quiet layer (RZS): {} checked, {} confirmed", t.layered, t.layered_ok);
    }
    for b in &t.broken {
        eprintln!("  BROKEN {b}");
    }
}

#[test]
fn shadows_and_stone_tests() {
    // a cell in the middle: 4 lines of 9 cells, the cell itself once
    assert_eq!(cells_count(shadow(idx(9, 9))), 33);
    // a corner: 3 half-lines of 4 cells
    assert_eq!(cells_count(shadow(idx(0, 0))), 13);
    let p = Position::from_moves(&[idx(9, 9), idx(10, 10), idx(8, 9)], false).unwrap();
    // Player 2 to move; as a template for Player 1 attacking, flip it
    let mut pt = p.clone();
    flip_side(&mut pt);
    // a far Player 2 stone
    let mut q = p.clone();
    q.make(idx(2, 16));
    assert_eq!(extra_defender_stones(&q, &pt, 2), Some(vec![idx(2, 16)]));
    assert!(isolated(&q, &[idx(2, 16)]));
    let f = [idx(2, 16)];
    let mut z = Zone::default();
    cells_set(&mut z.att, idx(9, 9));
    assert!(strict_ok(&q, &f, &z) && relaxed_ok(&q, &f, &z));
    // an attacker cell on a line through it, 4 away: neither
    cells_set(&mut z.att, idx(6, 16));
    assert!(!strict_ok(&q, &f, &z) && !relaxed_ok(&q, &f, &z));
    // a defender-list cell there: not strict, but one per window is allowed
    let mut z = Zone::default();
    cells_set(&mut z.def, idx(4, 16));
    assert!(!strict_ok(&q, &f, &z) && relaxed_ok(&q, &f, &z));
    // two in one window through it: no
    cells_set(&mut z.def, idx(5, 16));
    assert!(!relaxed_ok(&q, &f, &z));
    // the cell itself in a defender list: no
    let mut z = Zone::default();
    cells_set(&mut z.def, idx(2, 16));
    assert!(!relaxed_ok(&q, &f, &z));
    // a knight's move away is off its lines
    let mut z2 = Zone::default();
    cells_set(&mut z2.att, idx(3, 14));
    assert!(strict_ok(&q, &f, &z2));
    // a stone on a line through it, within 4: not isolated
    let mut q2 = p.clone();
    q2.make(idx(12, 9));
    assert!(!isolated(&q2, &[idx(12, 9)]));
    // relaxed: a lone attacker stone in the shadow is fine, an attacker pair next to it is not; one defender
    // stone per window is fine
    let pa = Position::from_moves(&[idx(9, 9), idx(3, 3), idx(5, 9), idx(16, 16), idx(0, 18)], false).unwrap();
    let mut ta = pa.clone();
    flip_side(&mut ta);
    let mut qa = pa.clone();
    qa.make(idx(7, 9));
    let fa = [idx(7, 9)];
    assert_eq!(extra_defender_stones(&qa, &ta, 2), Some(fa.to_vec()));
    assert!(!isolated(&qa, &fa) && relaxed_ok(&qa, &fa, &Zone::default()));
    let pb = Position::from_moves(&[idx(9, 9), idx(3, 3), idx(10, 9), idx(16, 16), idx(0, 18)], false).unwrap();
    let mut qb = pb.clone();
    qb.make(idx(8, 9));
    assert!(!relaxed_ok(&qb, &[idx(8, 9)], &Zone::default()));
    // a Player 1 stone in the difference, or different captures: no transfer
    let mut q3 = pt.clone();
    q3.make(idx(2, 16));
    assert_eq!(extra_defender_stones(&q3, &pt, 2), None);
    // the same position is no extra stone
    assert_eq!(extra_defender_stones(&pt, &pt, 2), Some(vec![]));
    assert!(!transfers(&pt, &pt, 2, &Zone::default(), true));
}

// The quick tests run beside long solves: a few minutes together. The long ones (`--ignored`) are the real check.
#[test]
fn transfer_lemma_quick() {
    for relaxed in [false, true] {
        let (t, zones) = lemma_fuzz(20, 7, 2, relaxed, 3000);
        report(if relaxed { "lemma, relaxed (quick)" } else { "lemma, strict (quick)" }, &t);
        assert!(zones > 0 && t.checked > 0, "no tactical proofs to check");
        // the quick budget leaves big proofs unchecked: up to a third
        t.assert_sound(34);
    }
}

#[test]
fn logged_transfers_quick() {
    for level in [1u8, 2] {
        let t = logged_transfers(15, 11, 6, level, 3000);
        report(&format!("df-pn's transfers, level {level} (quick)"), &t);
        assert!(t.checked > 0, "df-pn made no transfers");
        t.assert_sound(34);
    }
}

/// Games per seed of the long tests (PENTE_TEST_GAMES, default 150).
fn long_games() -> usize {
    std::env::var("PENTE_TEST_GAMES").ok().and_then(|v| v.parse().ok()).unwrap_or(150)
}

/// The long tests' seeds, or only the one in PENTE_TEST_SEED (to run them in chunks).
fn long_seeds<T: Copy>(all: &[(u64, T)]) -> Vec<(u64, T)> {
    match std::env::var("PENTE_TEST_SEED").ok().and_then(|v| v.parse::<u64>().ok()) {
        Some(s) => all.iter().copied().filter(|x| x.0 == s).collect(),
        None => all.to_vec(),
    }
}

#[test]
#[ignore] // tens of minutes: cargo test --release --test zone_transfer -- --ignored --nocapture
fn transfer_lemma_long() {
    let mut all = Tally::default();
    for (seed, relaxed) in long_seeds(&[(1u64, true), (2, true), (3, false), (4, true)]) {
        let (t, _) = lemma_fuzz(long_games(), seed, 4, relaxed, 20_000);
        report(&format!("lemma, seed {seed}, relaxed {relaxed}"), &t);
        all.add(t);
    }
    report("lemma (long)", &all);
    all.assert_sound(10);
}

#[test]
#[ignore]
fn logged_transfers_long() {
    let mut all = Tally::default();
    for (seed, level) in long_seeds(&[(21u64, 2u8), (22, 2), (23, 1)]) {
        let t = logged_transfers(long_games(), seed, 100, level, 20_000);
        report(&format!("df-pn's transfers, seed {seed}, level {level}"), &t);
        all.add(t);
    }
    report("df-pn's transfers (long)", &all);
    all.assert_sound(10);
    all.assert_classes();
}

/// df-pn's transfers in searches of quiet opening positions of `data/bench2.txt` (free rule, the quiet
/// benchmark's options and budget). In the random tournament positions above, df-pn only transfers at pass
/// stages and replay attacker nodes; on the quiet benchmark all transfers at replay defender nodes (two or more
/// extra stones) come from position 14, so the default set holds it. PENTE_TEST_POSITIONS: other 0-based
/// indices, comma-separated.
#[test]
#[ignore] // about 10 minutes: cargo test --release --test zone_transfer logged_transfers_quiet -- --ignored --nocapture
fn logged_transfers_quiet() {
    let text = std::fs::read_to_string("../data/bench2.txt").expect("../data/bench2.txt (run from native/)");
    let all: Vec<Position> = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| Position::from_moves(&l.split(' ').filter_map(parse_cell).collect::<Vec<_>>(), false).expect("a legal position"))
        .collect();
    let custom = std::env::var("PENTE_TEST_POSITIONS").ok();
    let idx: Vec<usize> = custom.as_deref().unwrap_or("14,1").split(',').filter_map(|x| x.trim().parse().ok()).collect();
    let ps: Vec<Position> = idx.iter().map(|&i| all[i].clone()).collect();
    let o = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, zone_transfer: 2, ..Default::default() };
    let t = logged_from(&ps, &o, 300_000, 8, 20, 20_000);
    report("df-pn's transfers, quiet positions", &t);
    t.assert_sound(10);
    t.assert_classes();
    if custom.is_none() {
        for site in 0..3 {
            assert!((0..4).any(|j| t.classes[site * 4 + j] > 0), "no transfer at the {} checked", SITES[site]);
        }
    }
}

/// `dfpn_sound`'s check with transfers on: quiet opening proofs of `data/bench2.txt` that used transfers, every
/// legal reply to the first move confirmed by a zone-free df-pn search (no pass proofs, no replays, no zones).
#[test]
#[ignore] // tens of minutes: PENTE_TEST_THREADS=3 cargo test --release --test zone_transfer quiet -- --ignored --nocapture
fn quiet_proofs_with_transfers_survive_every_reply() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let threads: usize = std::env::var("PENTE_TEST_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
    let text = std::fs::read_to_string("../data/bench2.txt").expect("../data/bench2.txt (run from native/)");
    let max_proofs: usize = std::env::var("PENTE_TEST_PROOFS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let tt = Table::with_bytes(1 << 30);
    let (mut proofs, mut replies) = (0, 0);
    let confirmed = AtomicUsize::new(0);
    let open = AtomicUsize::new(0);
    for line in text.lines() {
        if proofs >= max_proofs {
            break;
        }
        let mv: Vec<usize> = line.split(' ').filter_map(parse_cell).collect();
        let Ok(mut p) = Position::from_moves(&mv, false) else { continue };
        let o = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, zone_transfer: 2, ..Default::default() };
        let mut d = Dfpn::new(&tt, p.to_move, o);
        d.limit = 300_000;
        if d.solve(&mut p) != Some(true) || d.stats.transfer_hits == 0 {
            continue;
        }
        let Some(&first) = d.main_line(&p, 1).first() else { continue };
        proofs += 1;
        eprintln!("{line}: proven with {} transfers, {} replays", d.stats.transfer_hits, d.stats.sim_hits);
        p.make(first);
        let att = 3 - p.to_move;
        let rs = p.legal_moves();
        replies += rs.len();
        let next = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..threads {
                s.spawn(|| {
                    let own = Table::with_bytes(64 << 20);
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= rs.len() {
                            break;
                        }
                        let mut q = p.clone();
                        q.make(rs[k]);
                        assert!(q.winner != 3 - att, "{line}: reply {} wins for the defender", cell_name(rs[k]));
                        let ok = q.winner == att || q.winning_move(att).is_some() || Vcf::new(100_000).with_capture_threats(false).solve(&mut q, 10).is_some() || {
                            let o2 = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, pass_proofs: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
                            let mut c = Dfpn::new(&own, att, o2);
                            c.limit = 200_000;
                            c.solve(&mut q) == Some(true)
                        };
                        if ok { confirmed.fetch_add(1, Ordering::Relaxed) } else { open.fetch_add(1, Ordering::Relaxed) };
                    }
                });
            }
        });
        eprintln!("{line}: checked, running totals {} confirmed, {} open", confirmed.load(Ordering::Relaxed), open.load(Ordering::Relaxed));
    }
    let open = open.load(Ordering::Relaxed);
    eprintln!(
        "{proofs} quiet df-pn proofs with transfers; {replies} defender replies to their first move: {} confirmed independently, {open} beyond the checker's budget",
        confirmed.load(Ordering::Relaxed)
    );
    assert!(proofs > 0);
    // the checker has no pass proofs, so a hard quiet reply can be beyond it; many would hide a broken proof
    assert!(open * 20 <= replies, "{open} of {replies} replies not confirmed");
}

/// RZS, an exploration mode (`ProveOpts::rzs`, dfpn/zone.rs "Quiet nodes"): df-pn's transfers with zones through
/// quiet defender nodes, checked zone-free like every other transfer. Random tournament positions (quick), then
/// quiet opening positions of `data/bench2.txt` (PENTE_TEST_POSITIONS, default 14,1,3). Not part of the
/// certified checks: the mode's proofs stay uncertified whatever this finds.
#[test]
#[ignore] // minutes: cargo test --release --test zone_transfer rzs -- --ignored --nocapture
fn logged_transfers_rzs() {
    let mut rng = Rng(31);
    let ps: Vec<Position> = (0..30).filter_map(|g| random_position(&mut rng, g)).collect();
    let o = ProveOpts { rzs: 1, ..prove_opts(2) };
    let mut all = logged_from(&ps, &o, 60_000, 4, 40, 20_000);
    report("df-pn's transfers with RZS, random positions", &all);
    let text = std::fs::read_to_string("../data/bench2.txt").expect("../data/bench2.txt (run from native/)");
    let bench: Vec<Position> = text
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| Position::from_moves(&l.split(' ').filter_map(parse_cell).collect::<Vec<_>>(), false).expect("a legal position"))
        .collect();
    let idx: Vec<usize> = std::env::var("PENTE_TEST_POSITIONS").ok().as_deref().unwrap_or("14,1,3").split(',').filter_map(|x| x.trim().parse().ok()).collect();
    let ps: Vec<Position> = idx.iter().map(|&i| bench[i].clone()).collect();
    let o = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, zone_transfer: 2, rzs: 1, ..Default::default() };
    let t = logged_from(&ps, &o, 300_000, 8, 40, 20_000);
    report("df-pn's transfers with RZS, quiet positions", &t);
    all.add(t);
    report("df-pn's transfers with RZS (all)", &all);
    all.assert_sound(10);
}
