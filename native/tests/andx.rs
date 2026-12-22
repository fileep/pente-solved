//! The tree's AND expansion options (src/andx.rs, strategy item 3): per-reply mini-jobs after the reply stage's
//! replays (`--reply-jobs`) and the table-first shortcut (`--table-first`). Off, the expansion is as before; on, the
//! replies left explicit are a subset of those left without them, the accounting (proven at expansion + explicit =
//! replies) holds, a reply is proven at expansion only by a proof of its own position, a real disproof still ends
//! the stage, and proven trees still pass the zone-free check.
//!
//! The options are process-wide (`andx::set_for_test`), so every test here holds one lock.
//! cargo test --release --test andx -- --test-threads=2 --nocapture
use pente_core::andx::{self, AndxOpts};
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;

static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

/// Every flag off, with the other numbers changed (final jobs too, which need `reply_jobs`): the same as off.
const ZEROS: AndxOpts = AndxOpts { reply_jobs: 0, reply_jobs_total: 1, reply_giveup: (1, 1), table_first: 0, reply_jobs_final: 50_000, reply_jobs_few: 1000 };

/// Mini-jobs of 2000 MID calls, 200k at one node (small, for the tests), the default give-up; table-first and the
/// final jobs off.
const JOBS: AndxOpts = AndxOpts { reply_jobs: 2000, reply_jobs_total: 200_000, reply_giveup: (16, 4), table_first: 0, reply_jobs_final: 0, reply_jobs_few: 8 };

fn job_opts() -> ProveOpts {
    TreeOpts::default().job
}

fn mv(s: &str) -> Vec<usize> {
    s.split(' ').filter(|x| !x.is_empty()).map(|c| parse_cell(c).unwrap()).collect()
}

fn line(p: &Position) -> String {
    p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

/// Free-rule positions from random play where the side to move has no continuous-four win but has a threat-space
/// win within 3 threats (`vct`), or has none (as tests/ptree.rs picks them).
fn positions(n: usize, seed: u64, vct: bool) -> Vec<Position> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for g in 0..3000 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 12 + (g % 10) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        let me = p.to_move;
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || Vcf::new(20_000).with_capture_threats(false).solve(&mut p.clone(), 8).is_some() {
            continue;
        }
        if Vct::new(60_000).with_options(false, VCT_THREATS).solve(&mut p.clone(), 3).is_some() != vct {
            continue;
        }
        out.push(p);
    }
    out
}

/// AND positions (the defender to move, `att` attacking): the positions after the first move of a df-pn proof of
/// tactical positions (threat-space ones and harder ones), so that the attacker wins after most replies.
fn and_positions(n: usize) -> Vec<(Position, u8)> {
    let mut out = Vec::new();
    for (seed, vct) in [(4242u64, true), (99, false), (7, true), (31, false)] {
        for p in positions(8, seed, vct) {
            if out.len() >= n {
                return out;
            }
            let att = p.to_move;
            let tt = Table::with_bytes(32 << 20);
            let mut d = Dfpn::new(&tt, att, job_opts());
            d.limit = 300_000;
            if d.solve(&mut p.clone()) != Some(true) {
                continue;
            }
            let Some(&m) = d.main_line(&p, 1).first() else { continue };
            let mut q = p.clone();
            q.make(m);
            if q.winner != 0 || q.winning_move(q.to_move).is_some() || q.winning_move(att).is_some() {
                continue;
            }
            out.push((q, att));
        }
    }
    out
}

/// The reply stage (`execute`'s AND arm) of AND position `p` on a fresh table, with options `o`: the pass position
/// is searched first (`pass_limit` MID calls; 0: not at all, so the stage has no template), then the stage runs
/// with `force` (the tree's Replay act) or without (its ExpandAnd act). Deterministic.
fn stage(p: &Position, att: u8, pass_limit: u64, o: AndxOpts, force: bool) -> (Outcome, Table) {
    andx::set_for_test(Some(o));
    let tt = Table::with_bytes(64 << 20);
    let out = {
        let mut d = Dfpn::new(&tt, att, job_opts());
        if pass_limit > 0 {
            let mut t = p.clone();
            flip_side(&mut t);
            d.limit = pass_limit;
            let _ = d.solve(&mut t);
        }
        let stop = AtomicBool::new(false);
        execute(&mut d, &tt, &TreeOpts::default(), att, Input::And { pos: p.clone(), force, repro: false }, &stop)
    };
    (out, tt)
}

/// A reply stage's outcome: (open replies with their priors, replies, proven at expansion, disproved, template ok,
/// MID calls).
type Replies = (Vec<(u16, Prior)>, u32, u32, bool, bool, u64);

fn replies_of(out: Outcome) -> Replies {
    match out {
        Outcome::Replies { replies, n, cheap, disproved, tpl_ok, calls, .. } => (replies, n, cheap, disproved, tpl_ok, calls),
        Outcome::Pass { prior } => panic!("a pass child ({prior:?}), not a reply stage"),
        _ => panic!("not a reply stage"),
    }
}

fn with_reply(p: &Position, r: u16) -> Position {
    let mut q = p.clone();
    q.make(r as usize);
    q
}

/// A tree on `p` with `att` attacking, grown on `threads` workers with jobs of `job_nodes` MID calls for at most
/// `max_jobs` pieces of work, under options `o`.
fn grow(p: &Position, att: u8, job_nodes: u64, max_jobs: u64, threads: usize, o: AndxOpts) -> (Tree, Table) {
    andx::set_for_test(Some(o));
    let tt = Table::with_bytes(64 << 20);
    let t = Tree::new(&p.moves(), false, att, TreeOpts { job_nodes, ..Default::default() }).unwrap();
    let m = Mutex::new(t);
    {
        let stop = AtomicBool::new(false);
        let ctl = Ctl { stop: &stop, max_jobs, log: &|_s: &str| {} };
        run(&m, &tt, threads, &ctl);
    }
    (m.into_inner().unwrap(), tt)
}

/// The nodes without their seconds (which differ from run to run).
fn timeless(t: &Tree) -> Vec<Node> {
    t.nodes.iter().cloned().map(|mut n| {
        n.secs = 0.0;
        n
    }).collect()
}

fn expanded_nodes(t: &Tree) -> usize {
    t.nodes.iter().filter(|n| n.state == State::Expanded).count()
}

/// Explicit replies at the expanded AND nodes of `t`.
fn explicit_replies(t: &Tree) -> usize {
    t.nodes.iter().filter(|n| !n.or && n.state == State::Expanded && n.replies_done).map(|n| n.children.len()).sum()
}

/// Structural invariants (as tests/ptree.rs checks them): AND nodes account for every reply class, OR children
/// follow the candidate list, nothing is left busy, proven expanded nodes are proven by their children, and a
/// reload gives the same verdicts.
fn check_structure(t: &Tree) {
    for (i, n) in t.nodes.iter().enumerate() {
        assert!(!n.busy && !n.gen_busy, "node {i} left busy");
        if n.state != State::Expanded {
            continue;
        }
        if n.or {
            for (k, &c) in n.children.iter().enumerate() {
                assert_eq!(t.nodes[c as usize].mv, n.cands[k], "node {i}: child {k} is not candidate {k}");
            }
            if n.how == how::TREE {
                assert!(n.children.iter().any(|&c| t.nodes[c as usize].pn == 0));
            }
        } else if n.replies_done && n.how != how::DISPROVED {
            assert_eq!(n.n_cheap as usize + n.children.len(), n.n_replies as usize, "node {i} ({}): replies not accounted for", t.line(i as u32));
            assert_eq!(n.n_replies as usize, sym_replies(&t.position(i as u32)).len());
            if n.how == how::TREE {
                assert!(n.children.iter().all(|&c| t.nodes[c as usize].pn == 0));
            }
        }
    }
    t.validate().unwrap();
    let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
    for (i, (a, b)) in t.nodes.iter().zip(&t2.nodes).enumerate() {
        assert_eq!((a.pn == 0, a.dn == 0), (b.pn == 0, b.dn == 0), "node {i} ({}): verdict changed on reload", t.line(i as u32));
    }
}

/// The options are off unless given: the defaults, a command line without the flags (this test binary's), and the
/// parser.
#[test]
fn options_are_off_by_default() {
    let _g = serial();
    andx::set_for_test(None);
    assert!(!AndxOpts::default().active());
    assert_eq!(andx::get(), AndxOpts::default(), "the test binary's command line has no AND expansion flags");
    let a = |s: &str| -> Vec<String> { s.split(' ').map(String::from).collect() };
    assert_eq!(AndxOpts::from_args(&a("pente dfpn-tree --free --threads 2")).unwrap(), AndxOpts::default());
    let o = AndxOpts::from_args(&a("pente dfpn-tree --reply-jobs 10000 --table-first 8")).unwrap();
    assert_eq!(o, AndxOpts { reply_jobs: 10000, table_first: 8, ..AndxOpts::default() });
    assert!(o.active());
    let o = AndxOpts::from_args(&a("x --reply-jobs-total 500 --reply-giveup 12,3")).unwrap();
    assert_eq!(o, AndxOpts { reply_jobs_total: 500, reply_giveup: (12, 3), ..AndxOpts::default() });
    assert!(!o.active(), "--reply-jobs-total alone is not --reply-jobs");
    let o = AndxOpts::from_args(&a("x --reply-jobs 10000 --reply-jobs-final 100000 --reply-jobs-few 6")).unwrap();
    assert_eq!(o, AndxOpts { reply_jobs: 10000, reply_jobs_final: 100_000, reply_jobs_few: 6, ..AndxOpts::default() });
    assert!(!AndxOpts::from_args(&a("x --reply-jobs-final 100000")).unwrap().active(), "--reply-jobs-final alone is not --reply-jobs");
    for bad in ["x --reply-jobs", "x --reply-jobs ten", "x --reply-giveup 16", "x --reply-giveup 16,0", "x --table-first -1", "x --reply-jobs-final", "x --reply-jobs-few x"] {
        assert!(AndxOpts::from_args(&a(bad)).is_err(), "{bad}");
    }
}

/// Flags off: the reply stage (with and without a pass template, forced or not) and a whole tree on one thread are
/// the same whether the options are the command line's (none) or all zero with other totals and give-ups.
#[test]
fn flags_off_identical_outcomes() {
    let _g = serial();
    let ps = and_positions(10);
    assert!(ps.len() >= 8, "only {} AND positions", ps.len());
    for (p, att) in &ps {
        for (pass_limit, force) in [(20_000, true), (0, true), (0, false)] {
            andx::set_for_test(None);
            assert_eq!(andx::get(), AndxOpts::default());
            let (a, _) = stage(p, *att, pass_limit, AndxOpts::default(), force);
            let (b, _) = stage(p, *att, pass_limit, ZEROS, force);
            match (a, b) {
                (Outcome::Pass { prior: x }, Outcome::Pass { prior: y }) => assert_eq!(x, y),
                (a, b) => assert_eq!(replies_of(a), replies_of(b), "{}", line(p)),
            }
        }
    }
    for (p, att) in ps.iter().take(4) {
        let (a, _) = grow(p, *att, 30, 300, 1, AndxOpts::default());
        let (b, _) = grow(p, *att, 30, 300, 1, ZEROS);
        assert_eq!(timeless(&a), timeless(&b), "{}: the tree differs with the flags at zero", line(p));
        assert_eq!((a.jobs, a.calls), (b.jobs, b.calls));
    }
    andx::set_for_test(None);
}

/// With `--reply-jobs`: on 10 AND positions (and a wide tournament one whose replays give up), the replies left
/// explicit are a subset of those left without the jobs, the accounting holds (proven at expansion + explicit =
/// replies), no disproof appears, and the replies the jobs proved are proofs: a sample is re-proved by direct df-pn
/// on a fresh table.
#[test]
fn reply_jobs_leave_a_subset_explicit() {
    let _g = serial();
    let mut cases: Vec<(Position, u8, u64)> = and_positions(10).into_iter().map(|(p, a)| (p, a, 20_000)).collect();
    assert!(cases.len() >= 8, "only {} AND positions", cases.len());
    // the 18-stone tournament position of tests/proofs_reload.rs with a far Player 1 stone added: a wide AND node
    // with a real pass proof, whose replays prove only the far replies (tests/ptree.rs, rereplay_wide)
    let m18 = mv("K10 O16 E15 D15 P16 C16 J9 C17 B15 J10 H9 D17 C14 E18 E17 J11 Q16 N16");
    let p18 = Position::from_moves(&m18, true).unwrap();
    let stones = p18.moves();
    let far = p18.legal_moves().into_iter().max_by_key(|&c| stones.iter().map(|&s| cheb(c, s)).min().unwrap_or(99)).unwrap();
    let mut p19 = p18.clone();
    p19.make(far);
    cases.push((p19, p18.to_move, 100_000));
    let (mut base_open, mut jobs_open, mut checked) = (0usize, 0usize, 0usize);
    for (p, att, pass_limit) in &cases {
        let (b, _) = stage(p, *att, *pass_limit, AndxOpts::default(), true);
        let (bo, bn, bc, bd, bt, _) = replies_of(b);
        let (j, tt) = stage(p, *att, *pass_limit, JOBS, true);
        let (jo, jn, jc, jd, jt, calls) = replies_of(j);
        assert_eq!((bn, bt), (jn, jt), "{}", line(p));
        assert!(!bd && !jd, "{}: a disproof", line(p));
        assert_eq!(bc as usize + bo.len(), bn as usize);
        assert_eq!(jc as usize + jo.len(), jn as usize);
        let bset: Vec<u16> = bo.iter().map(|x| x.0).collect();
        for (r, _) in &jo {
            assert!(bset.contains(r), "{}: reply {} is explicit with the jobs but not without", line(p), cell_name(*r as usize));
        }
        // the replies the jobs proved: proven in the table, and a sample re-proved on a fresh table
        let jset: Vec<u16> = jo.iter().map(|x| x.0).collect();
        let newly: Vec<u16> = bset.iter().copied().filter(|r| !jset.contains(r)).collect();
        for &r in &newly {
            let q = with_reply(p, r);
            assert!(matches!(prior(&tt, &q, *att, 10), Prior::Proven(_)), "{} {}: counted proven, not in the table", line(p), cell_name(r as usize));
        }
        for &r in newly.iter().step_by((newly.len() / 3).max(1)).take(3) {
            let own = Table::with_bytes(64 << 20);
            let mut dc = Dfpn::new(&own, *att, job_opts());
            dc.limit = 300_000;
            assert_eq!(dc.solve(&mut with_reply(p, r)), Some(true), "{} {}: a reply proven by its job is not re-proved", line(p), cell_name(r as usize));
            checked += 1;
        }
        println!(
            "{} ({}): {bn} replies, template {bt}; explicit {} without the jobs, {} with them ({} MID calls in the stage)",
            line(p),
            if p.tournament { "tournament" } else { "free" },
            bo.len(),
            jo.len(),
            calls
        );
        base_open += bo.len();
        jobs_open += jo.len();
    }
    println!("explicit replies: {base_open} without the jobs, {jobs_open} with them; {checked} re-proved on a fresh table");
    assert!(jobs_open < base_open, "the jobs proved no reply");
    andx::set_for_test(None);
}

/// An AND position where two of the defender's replies win for it (they make an open four: the attacker's own open
/// three is too slow) and the others lose to the attacker's open three: Player 1 K10 L10 M10 (and D17), Player 2
/// C15 D15 E15, Player 2 to move.
fn open_four_position() -> (Position, u8) {
    let p = Position::from_moves(&mv("K10 C15 L10 D15 M10 E15 D17"), false).unwrap();
    assert_eq!(p.to_move, 2);
    (p, 1)
}

/// A reply after which the defender wins is never proven by the jobs: B15 and F15 (the open fours) stay explicit,
/// with their jobs' disproof within the width (df-pn stores a real disproof only at a defender-to-move position, so
/// it is not one the stage takes as real), and the stage is not reported disproved.
#[test]
fn a_reply_that_wins_for_the_defender_stays_open() {
    let _g = serial();
    let (p, att) = open_four_position();
    let losing = [parse_cell("B15").unwrap() as u16, parse_cell("F15").unwrap() as u16];
    // the defender really wins after them: df-pn on a fresh table finds no proof (a disproof)
    for &r in &losing {
        let own = Table::with_bytes(16 << 20);
        let mut d = Dfpn::new(&own, att, job_opts());
        d.limit = 100_000;
        assert_eq!(d.solve(&mut with_reply(&p, r)), Some(false), "{}: not a defender win", cell_name(r as usize));
    }
    for pass_limit in [20_000u64, 0] {
        let (b, _) = stage(&p, att, pass_limit, AndxOpts::default(), true);
        let (bo, bn, bc, bd, bt, _) = replies_of(b);
        let (j, tt) = stage(&p, att, pass_limit, AndxOpts { reply_giveup: (1000, 1), reply_jobs_total: u64::MAX, reply_jobs_final: 20_000, reply_jobs_few: 8, ..JOBS }, true);
        let (jo, jn, jc, jd, _, calls) = replies_of(j);
        assert!(!bd && !jd);
        assert_eq!(bc as usize + bo.len(), bn as usize);
        assert_eq!(jc as usize + jo.len(), jn as usize);
        for &r in &losing {
            let x = jo.iter().find(|x| x.0 == r).unwrap_or_else(|| panic!("{} not explicit", cell_name(r as usize)));
            // the job's disproof within the width
            assert_eq!(x.1, Prior::Wd, "{}", cell_name(r as usize));
            assert!(!matches!(prior(&tt, &with_reply(&p, r), att, 10), Prior::Proven(_)));
        }
        println!(
            "template {bt} (pass search {pass_limit}): {bn} replies; explicit {} without the jobs, {} with them ({calls} MID calls): {}",
            bo.len(),
            jo.len(),
            jo.iter().map(|x| format!("{} {:?}", cell_name(x.0 as usize), x.1)).collect::<Vec<_>>().join(", ")
        );
        assert!(jo.iter().all(|x| bo.iter().any(|y| y.0 == x.0)));
        // with the template the replays leave only the hard replies; without it the jobs prove the far ones
        assert!(if bt { jo.len() <= bo.len() } else { jo.len() < bo.len() });
    }
    andx::set_for_test(None);
}

/// The final jobs (`--reply-jobs-final`): they run only at a wide node whose mini-jobs proved at least K replies
/// and left at most K open; there the replies left explicit are a subset of the mini-jobs' alone, the accounting
/// holds, every reply they prove is proven in the table and (a sample) re-proved by direct df-pn on a fresh table,
/// and a reply after which the defender wins stays explicit. Elsewhere the stage is the same as without them.
#[test]
fn final_jobs_finish_wide_nodes_only() {
    let _g = serial();
    let small = AndxOpts { reply_giveup: (1000, 1), reply_jobs_total: u64::MAX, ..JOBS };
    let fin = AndxOpts { reply_jobs_final: 30_000, reply_jobs_few: 8, ..small };
    // the open-four position without a template: the mini-jobs prove the far replies (hundreds), a few are left
    let (p, att) = open_four_position();
    let ra = replies_of(stage(&p, att, 0, small, true).0);
    let (ao, an, ac, _, at, acalls) = ra.clone();
    assert!(!at && ac as usize >= 8 && !ao.is_empty() && ao.len() <= 8, "the mini-jobs left {} of {an} open", ao.len());
    let (b, tt) = stage(&p, att, 0, fin, true);
    let (bo, bn, bc, bd, _, bcalls) = replies_of(b);
    assert!(!bd);
    assert_eq!(bc as usize + bo.len(), bn as usize);
    assert!(bcalls > acalls, "the final jobs did not run");
    assert!(bo.iter().all(|x| ao.iter().any(|y| y.0 == x.0)), "explicit with the final jobs, not without");
    for r in ["B15", "F15"] {
        assert!(bo.iter().any(|x| x.0 == parse_cell(r).unwrap() as u16), "{r} not explicit");
    }
    let newly: Vec<u16> = ao.iter().map(|x| x.0).filter(|r| !bo.iter().any(|y| y.0 == *r)).collect();
    for &r in &newly {
        assert!(matches!(prior(&tt, &with_reply(&p, r), att, 10), Prior::Proven(_)));
        let own = Table::with_bytes(64 << 20);
        let mut dc = Dfpn::new(&own, att, job_opts());
        dc.limit = 300_000;
        assert_eq!(dc.solve(&mut with_reply(&p, r)), Some(true), "{}: proven by its final job, not re-proved", cell_name(r as usize));
    }
    println!(
        "{}: mini-jobs leave {} open ({acalls} MID calls); with the final jobs {} ({bcalls} MID calls): {}",
        line(&p),
        ao.len(),
        bo.len(),
        bo.iter().map(|x| format!("{} {:?}", cell_name(x.0 as usize), x.1)).collect::<Vec<_>>().join(", ")
    );
    // more left than K, or fewer proven by the mini-jobs than K: no final jobs, the stage as without them
    let mut ks = vec![ac as usize + 1];
    if ao.len() >= 2 {
        ks.push(ao.len() - 1);
    }
    for k in ks {
        assert_eq!(replies_of(stage(&p, att, 0, AndxOpts { reply_jobs_few: k, ..fin }, true).0), ra, "final jobs with K = {k}");
    }
    // with the pass template the replays leave only the hard replies and the mini-jobs prove none of them: no final
    // jobs (a narrow node)
    let (c, _) = stage(&p, att, 20_000, fin, true);
    let (d, _) = stage(&p, att, 20_000, small, true);
    assert_eq!(replies_of(c), replies_of(d));
    // AND positions from tactical proofs: never more explicit than the mini-jobs alone leave
    let (mut sa, mut sb) = (0, 0);
    for (p, att) in and_positions(6) {
        let (a, _) = stage(&p, att, 20_000, small, true);
        let (b, _) = stage(&p, att, 20_000, fin, true);
        let (ao, an, ..) = replies_of(a);
        let (bo, bn, bc, bd, ..) = replies_of(b);
        assert!(!bd && an == bn && bc as usize + bo.len() == bn as usize);
        assert!(bo.iter().all(|x| ao.iter().any(|y| y.0 == x.0)), "{}", line(&p));
        sa += ao.len();
        sb += bo.len();
    }
    println!("AND positions: explicit {sa} with the mini-jobs alone, {sb} with the final jobs");
    andx::set_for_test(None);
}

/// A real disproof of a reply in the table ends the stage as disproved: found by the lookups before the jobs (as
/// before), or arriving while the jobs run (as from another worker; the stage reads each reply's prior before and
/// after its job). The disproof is the defender's real win after B15 of `open_four_position`, written as df-pn
/// writes a defender's forced win.
#[test]
fn a_real_disproof_ends_the_stage() {
    let _g = serial();
    let (p, att) = open_four_position();
    let b15 = with_reply(&p, parse_cell("B15").unwrap() as u16);
    let dis = Entry { pn: INF, dn: 0, best: NOMOVE, width: 255, work: 1 };
    let o = AndxOpts { reply_giveup: (1000, 1), reply_jobs_total: u64::MAX, ..JOBS };
    andx::set_for_test(Some(o));
    let stop = AtomicBool::new(false);
    // in the table before the stage: the lookups end it, with the jobs on or off
    for x in [AndxOpts::default(), o] {
        andx::set_for_test(Some(x));
        let tt = Table::with_bytes(64 << 20);
        tt.put(table_key(&b15, att), dis);
        let mut d = Dfpn::new(&tt, att, job_opts());
        let (_, _, _, disproved, _, _) = replies_of(execute(&mut d, &tt, &TreeOpts::default(), att, Input::And { pos: p.clone(), force: true, repro: false }, &stop));
        assert!(disproved);
    }
    // arriving while the jobs run: no template (every reply gets a job, far from D17 first: B15 comes near the end);
    // once the first job's reply has an entry, the disproof is written
    andx::set_for_test(Some(o));
    let tt = Table::with_bytes(64 << 20);
    let rs = sym_replies(&p);
    let last = parse_cell("D17").unwrap();
    let first = rs.iter().copied().max_by_key(|&r| (cheb(r as usize, last), std::cmp::Reverse(r))).unwrap();
    let q_first = with_reply(&p, first);
    let out = std::thread::scope(|s| {
        let h = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, || {
                let mut d = Dfpn::new(&tt, att, job_opts());
                execute(&mut d, &tt, &TreeOpts::default(), att, Input::And { pos: p.clone(), force: true, repro: false }, &stop)
            })
            .unwrap();
        let t0 = std::time::Instant::now();
        while tt.get(table_key(&q_first, att)).is_none() && t0.elapsed().as_secs() < 60 {
            std::hint::spin_loop();
        }
        assert!(tt.get(table_key(&b15, att)).is_none(), "B15 was searched before the first reply");
        tt.put(table_key(&b15, att), dis);
        h.join().unwrap()
    });
    let (open, n, cheap, disproved, tpl_ok, _) = replies_of(out);
    println!("first job {}; stage: disproved {disproved}, {cheap} of {n} proven before it ended, template {tpl_ok}", cell_name(first as usize));
    assert!(!tpl_ok && disproved && open.is_empty());
    // and the same stage without the disproof goes on to the end
    let (j, _) = stage(&p, att, 0, o, true);
    assert!(!replies_of(j).3);
    andx::set_for_test(None);
}

/// Table-first: a seeded AND leaf with all but one reply proven in the table (the seeds written with `put_proof`, as
/// a seed file would give them) whose pass position is not proven expands with no pass child: one explicit reply,
/// the rest proven at expansion, the reply accounting checked by `validate`; and it is proven once that reply is.
/// Off, or with more than K replies open, it gets its pass child as before.
#[test]
fn table_first_skips_the_pass_child() {
    let _g = serial();
    let m = mv("K10 J11 H10 J10 J9");
    let p = Position::from_moves(&m, false).unwrap();
    let att = 1;
    assert_eq!(p.to_move, 2);
    let rs = sym_replies(&p);
    // the reply held out: the one nearest the last move
    let last = parse_cell("J9").unwrap();
    let mut order: Vec<u16> = rs.clone();
    order.sort_by_key(|&r| (cheb(r as usize, last), r));
    let seeded = |hold: usize| -> Table {
        let tt = Table::with_bytes(64 << 20);
        for &r in &order[hold..] {
            put_proof(&tt, &with_reply(&p, r), att, NOMOVE);
        }
        tt
    };
    let stop = AtomicBool::new(false);
    let expand = |tt: &Table, o: AndxOpts| -> Outcome {
        andx::set_for_test(Some(o));
        let mut d = Dfpn::new(tt, att, job_opts());
        execute(&mut d, tt, &TreeOpts::default(), att, Input::And { pos: p.clone(), force: false, repro: false }, &stop)
    };
    let tf = AndxOpts { table_first: 8, ..AndxOpts::default() };
    // off: the pass child, as before
    assert!(matches!(expand(&seeded(1), AndxOpts::default()), Outcome::Pass { .. }));
    // more than 8 replies open: the pass child
    assert!(matches!(expand(&seeded(9), tf), Outcome::Pass { .. }));
    // 8 open: the reply stage, no template, every open reply explicit
    let (open, n, cheap, disproved, tpl_ok, _) = replies_of(expand(&seeded(8), tf));
    assert_eq!((n as usize, cheap as usize, open.len(), disproved, tpl_ok), (rs.len(), rs.len() - 8, 8, false, false));
    // one open: into a tree
    let tt = seeded(1);
    let out = expand(&tt, tf);
    let mut t = Tree::new(&m, false, att, TreeOpts::default()).unwrap();
    assert!(!t.nodes[0].or);
    t.nodes[0].busy = true;
    t.apply(0, Act::ExpandAnd, out, &tt);
    let r = &t.nodes[0];
    assert_eq!((r.state, r.pass, r.replies_done, r.children.len(), r.n_cheap as usize, r.n_replies as usize), (State::Expanded, NONE, true, 1, rs.len() - 1, rs.len()));
    assert_eq!(t.nodes[r.children[0] as usize].mv, order[0]);
    assert_ne!(t.nodes[0].pn, 0, "proven with a reply open");
    check_structure(&t);
    println!("{}: {} replies, {} proven in the table, explicit {}", line(&p), rs.len(), rs.len() - 1, cell_name(order[0] as usize));
    // the open reply proven: the node is proven through the tree, and the proof is in the table
    let c = t.nodes[0].children[0];
    t.apply(c, Act::Push, Outcome::Push { proven: vec![c], tried: vec![c], calls: 0, secs: 0.0 }, &tt);
    assert_eq!((t.nodes[0].pn, t.nodes[0].how), (0, how::TREE));
    assert!(tt.get(table_key(&p, att)).is_some_and(|e| e.pn == 0));
    check_structure(&t);
    // with the jobs as well: the open reply gets a job, the accounting holds
    let (open, n, cheap, _, _, _) = replies_of(expand(&seeded(1), AndxOpts { reply_jobs: 500, ..tf }));
    assert_eq!(cheap as usize + open.len(), n as usize);
    // forced (the Replay act) is not affected: no pass test there in any case
    let (open, _, _, _, _, _) = replies_of({
        andx::set_for_test(Some(tf));
        let tt = seeded(9);
        let mut d = Dfpn::new(&tt, att, job_opts());
        execute(&mut d, &tt, &TreeOpts::default(), att, Input::And { pos: p.clone(), force: true, repro: false }, &stop)
    });
    assert_eq!(open.len(), 9);
    andx::set_for_test(None);
}

/// Trees grown with the mini-jobs and table-first on (1 and 2 workers): the structure holds, no real disproof is
/// claimed, whatever the tree proves df-pn proves too, the small proven trees pass the zone-free check (every reply
/// a job proved at expansion is re-proved by the independent checker), and one worker gives the same tree twice.
#[test]
fn trees_with_reply_jobs_are_sound() {
    let _g = serial();
    let on = AndxOpts { reply_jobs: 300, reply_jobs_total: 30_000, reply_giveup: (16, 4), table_first: 8, reply_jobs_final: 3000, reply_jobs_few: 2 };
    let mut ps: Vec<(Position, u64, u64)> = positions(6, 4242, true).into_iter().map(|p| (p, 30, 1500)).collect();
    ps.extend(positions(4, 99, false).into_iter().map(|p| (p, 300, 800)));
    let (mut proven, mut verified, mut ex_on, mut ex_off) = (0, 0, 0, 0);
    for (k, (p, job, max_jobs)) in ps.iter().enumerate() {
        let att = p.to_move;
        let (off, _) = grow(p, att, *job, *max_jobs, 1, AndxOpts::default());
        let threads = 1 + k % 2;
        let (t, _) = grow(p, att, *job, *max_jobs, threads, on);
        check_structure(&t);
        assert_ne!(t.nodes[0].dn, 0, "a real disproof claimed");
        ex_on += explicit_replies(&t);
        ex_off += explicit_replies(&off);
        let (nn, ne) = (t.nodes.len(), expanded_nodes(&t));
        println!(
            "{} ({threads} workers): {} with {nn} nodes ({ne} expanded, {} explicit replies) in {} jobs; flags off: {} with {} nodes ({} explicit replies)",
            line(p),
            t.root_status(),
            explicit_replies(&t),
            t.jobs,
            off.root_status(),
            off.nodes.len(),
            explicit_replies(&off)
        );
        if threads == 1 {
            let (t2, _) = grow(p, att, *job, *max_jobs, 1, on);
            assert_eq!(timeless(&t), timeless(&t2), "{}: one worker gave two different trees", line(p));
        }
        if t.nodes[0].pn != 0 {
            continue;
        }
        proven += 1;
        let direct_tt = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&direct_tt, att, job_opts());
        d.limit = 300_000;
        assert_eq!(d.solve(&mut p.clone()), Some(true), "the tree proved a position df-pn does not");
        if ne > 0 && nn <= 80 && verified < 3 {
            let mut c = CheckOpts::new(10, 5, 200_000);
            c.threads = 1;
            let r = t.verify(&c);
            println!("  verify: {} AND nodes, {} replies ({} explicit), {}/{} re-proved, refuted {:?}, unconfirmed {:?}", r.and_nodes, r.replies, r.by_tree, r.confirmed, r.checked, r.refuted, r.unconfirmed);
            assert!(r.verified());
            verified += 1;
        }
    }
    println!("{proven} of {} trees proven, {verified} verified; explicit replies {ex_on} with the flags, {ex_off} without", ps.len());
    assert!(proven >= 7, "only {proven} trees proven");
    assert!(verified >= 2, "only {verified} proven trees verified");
    andx::set_for_test(None);
}
