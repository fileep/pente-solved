//! Playout triage of the reply stage (GPU plan item B: src/triage.rs, `andx::TriageOpts`, `ptree::reply_stage`).
//! Off, or with the scores alone, the reply stage is unchanged; with each flag the reply accounting holds (proven at
//! expansion + explicit = replies), a reply counts proven only with a proof of its own position in the table, the
//! explicit set changes only by the replies whose mini-jobs were skipped, `--reply-order hard` returns a permutation
//! of the same open replies, starting proof numbers stay those of unproven nodes, and trees grown with the flags pass
//! `validate()`.
//!
//! The tests use CPU playouts (`--reply-gpu-cpu`) with 8 games per reply. The options are process-wide (and so is the
//! playout service, started by the first request with the options then in force), so every test holds one lock.
//! cargo test --release --test triage -- --test-threads=2 --nocapture
use pente_core::andx::{self, AndxOpts, TriageOpts};
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use pente_core::threat::*;
use pente_core::triage::{self, fate};
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;
use std::time::Duration;

static SERIAL: Mutex<()> = Mutex::new(());

fn serial() -> std::sync::MutexGuard<'static, ()> {
    SERIAL.lock().unwrap_or_else(|e| e.into_inner())
}

/// Scores only, from CPU playouts (8 games per reply), no wait limit to speak of: no flag that changes the stage.
const SCORE: TriageOpts = TriageOpts { score: true, cpu: true, order_hard: false, jobs_easy: false, skip_below: None, start_pn: 0, wait_ms: 120_000, playouts: 8 };

/// Mini-jobs of 2000 MID calls on every open reply (no give-up, no total), final jobs off.
const JOBS: AndxOpts = AndxOpts { reply_jobs: 2000, reply_jobs_total: u64::MAX, reply_giveup: (1000, 1), table_first: 0, reply_jobs_final: 0, reply_jobs_few: 8 };

/// As the top tree runs them (scaled down): give-up and total on, final jobs on.
const TOPLIKE: AndxOpts = AndxOpts { reply_jobs: 2000, reply_jobs_total: 200_000, reply_giveup: (16, 4), table_first: 8, reply_jobs_final: 20_000, reply_jobs_few: 8 };

fn job_opts() -> ProveOpts {
    TreeOpts::default().job
}

fn line(p: &Position) -> String {
    p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

fn with_reply(p: &Position, r: u16) -> Position {
    let mut q = p.clone();
    q.make(r as usize);
    q
}

/// Free-rule positions from random play where the side to move has no continuous-four win but has a threat-space
/// win within 3 threats (`vct`), or has none (as tests/andx.rs picks them).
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
/// tactical positions, so that the attacker wins after most replies (as tests/andx.rs makes them).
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

/// The reply stage (`execute`'s AND arm) of AND position `p` on a fresh table under AND options `o` and triage options
/// `g` (None: the command line's, which has none): the pass position is searched first (`pass_limit` MID calls; 0: not
/// at all, so the stage has no template), then the stage runs, forced or not. Deterministic for given scores. Returns
/// the outcome, the table and the triage's record of the stage (with the scores on).
fn stage(p: &Position, att: u8, pass_limit: u64, o: AndxOpts, g: Option<TriageOpts>, force: bool) -> (Outcome, Table, Option<triage::StageRecord>) {
    andx::set_for_test(Some(o));
    andx::set_triage_for_test(g);
    let tt = Table::with_bytes(64 << 20);
    let _ = triage::take_record();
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
    let rec = triage::take_record();
    (out, tt, rec)
}

/// The scores of every reply of `p` (CPU playouts, as the stage gets them).
fn scores_of(p: &Position, att: u8) -> Vec<f32> {
    andx::set_triage_for_test(Some(SCORE));
    triage::scores(p, att, &sym_replies(p), Duration::from_secs(120)).expect("scores")
}

/// The parser: off by default, each flag, and the errors (a value missing or malformed, a flag without
/// `--reply-gpu`).
#[test]
fn options_parse() {
    let _g = serial();
    andx::set_triage_for_test(None);
    assert_eq!(andx::triage(), TriageOpts::default(), "the test binary's command line has no triage flags");
    let a = |s: &str| -> Vec<String> { s.split(' ').map(String::from).collect() };
    assert_eq!(TriageOpts::from_args(&a("pente dfpn-tree --free --reply-jobs 10000 --table-first 8")).unwrap(), TriageOpts::default());
    let o = TriageOpts::from_args(&a("x --reply-gpu --reply-order hard --reply-jobs-order easy --reply-skip-below 0.25 --reply-start-pn 8 --reply-wait-ms 500")).unwrap();
    assert_eq!(o, TriageOpts { score: true, order_hard: true, jobs_easy: true, skip_below: Some(0.25), start_pn: 8, wait_ms: 500, ..TriageOpts::default() });
    let o = TriageOpts::from_args(&a("x --reply-gpu-cpu --reply-order sym --reply-jobs-order far")).unwrap();
    assert_eq!(o, TriageOpts { score: true, cpu: true, ..TriageOpts::default() });
    for bad in [
        "x --reply-order hard",
        "x --reply-jobs-order easy",
        "x --reply-skip-below 0.3",
        "x --reply-start-pn 8",
        "x --reply-gpu --reply-order",
        "x --reply-gpu --reply-order hardest",
        "x --reply-gpu --reply-jobs-order near",
        "x --reply-gpu --reply-skip-below 2",
        "x --reply-gpu --reply-skip-below x",
        "x --reply-gpu --reply-start-pn -1",
        "x --reply-gpu --reply-wait-ms",
    ] {
        assert!(TriageOpts::from_args(&a(bad)).is_err(), "{bad}");
    }
}

/// Scores are shares of games in [0, 1], the same on every request (seeded by the child position), and a reply that
/// wins at once for a side scores 1 or 0; the hardness ranks and starting numbers stay in range.
#[test]
fn scores_are_deterministic() {
    let _g = serial();
    let ps = and_positions(3);
    for (p, att) in &ps {
        let a = scores_of(p, *att);
        let b = scores_of(p, *att);
        assert_eq!(a, b);
        assert_eq!(a.len(), sym_replies(p).len());
        assert!(a.iter().all(|&s| (0.0..=1.0).contains(&s)));
        let idx: Vec<usize> = (0..a.len()).collect();
        let rk = triage::hardness_ranks(&a, &idx);
        assert!(rk.iter().all(|&r| (0.0..=1.0).contains(&r)));
        // the hardest reply ranks highest; 1 when no other reply ties its score (tied replies share a rank)
        let hardest = (0..a.len()).min_by(|&x, &y| a[x].total_cmp(&a[y])).unwrap();
        assert_eq!(rk[hardest], rk.iter().cloned().fold(0.0f64, f64::max));
        let ties = a.iter().filter(|&&s| s == a[hardest]).count();
        assert_eq!(rk[hardest], (a.len() - ties) as f64 / (a.len() - 1) as f64);
        println!("{}: {} replies, scores {:.3} to {:.3}", line(p), a.len(), a.iter().cloned().fold(1.0f32, f32::min), a.iter().cloned().fold(0.0f32, f32::max));
    }
    for (k, r) in [(0u32, 0.0), (8, 0.0), (8, 1.0), (8, 0.5), (u32::MAX, 1.0)] {
        let v = triage::start_pn(k, r);
        assert!(v >= 1 && v < INF, "start_pn({k}, {r}) = {v}");
    }
    assert_eq!(triage::start_pn(8, 1.0), 9);
    assert_eq!(triage::start_pn(8, 0.0), 1);
    // a reply that completes five for the defender: the attacker's score 0
    let p = Position::from_moves(&"K10 C15 L10 D15 M10 E15 D17 F15 A1".split(' ').map(|c| parse_cell(c).unwrap()).collect::<Vec<_>>(), false).unwrap();
    assert_eq!(p.to_move, 2);
    let rs = sym_replies(&p);
    let s = scores_of(&p, 1);
    let g15 = rs.iter().position(|&r| r as usize == parse_cell("G15").unwrap()).unwrap();
    assert_eq!(s[g15], 0.0, "five in a row for the defender");
    andx::set_triage_for_test(None);
}

/// Flags off: the reply stage on 10 AND positions (with and without a template, forced or not, with and without the
/// mini-jobs) gives the same outcome whether the triage options are the command line's (none), explicitly off, or
/// the scores alone; and an unanswered request (a wait of 0 ms on replies not yet scored) leaves the stage as off.
#[test]
fn flags_off_identical_outcomes() {
    let _g = serial();
    let ps = and_positions(10);
    assert!(ps.len() >= 8, "only {} AND positions", ps.len());
    let mut n = 0;
    for (p, att) in &ps {
        for (pass_limit, force, o) in [(20_000, true, AndxOpts::default()), (0, true, AndxOpts::default()), (0, false, AndxOpts::default()), (20_000, true, TOPLIKE), (0, true, JOBS)] {
            let (a, _, ra) = stage(p, *att, pass_limit, o, None, force);
            let (b, _, rb) = stage(p, *att, pass_limit, o, Some(TriageOpts::default()), force);
            let (c, _, rc) = stage(p, *att, pass_limit, o, Some(SCORE), force);
            assert!(ra.is_none() && rb.is_none(), "a record without the scores");
            match (a, b, c) {
                (Outcome::Pass { prior: x }, Outcome::Pass { prior: y }, Outcome::Pass { prior: z }) => {
                    assert_eq!(x, y);
                    assert_eq!(x, z);
                }
                (a, b, c) => {
                    let a = replies_of(a);
                    assert_eq!(a, replies_of(b), "{}", line(p));
                    assert_eq!(a, replies_of(c), "{}: the scores alone changed the stage", line(p));
                    let rc = rc.expect("the scored stage's record");
                    assert!(rc.scores.is_some());
                    assert_eq!(rc.explicit, a.0.iter().map(|x| x.0).collect::<Vec<_>>());
                    n += 1;
                }
            }
        }
    }
    println!("{n} reply stages identical with the triage off and with the scores alone");
    // an unanswered request: a position whose replies were never scored, a wait of 0 ms
    let (p, att) = &ps[0];
    let mut q = p.clone();
    let far = q.legal_moves().into_iter().max_by_key(|&c| q.moves().iter().map(|&s| cheb(c, s)).min().unwrap_or(99)).unwrap();
    q.make(far);
    let far2 = q.legal_moves().into_iter().filter(|&c| c != far).max_by_key(|&c| q.moves().iter().map(|&s| cheb(c, s)).min().unwrap_or(99)).unwrap();
    q.make(far2);
    let (a, _, _) = stage(&q, *att, 20_000, TOPLIKE, None, true);
    let (b, _, rb) = stage(&q, *att, 20_000, TOPLIKE, Some(TriageOpts { wait_ms: 0, order_hard: true, jobs_easy: true, start_pn: 8, skip_below: Some(0.9), ..SCORE }), true);
    let rb = rb.unwrap();
    assert!(rb.scores.is_none(), "answered in 0 ms");
    assert_eq!(replies_of(a), replies_of(b), "an unanswered request changed the stage");
    andx::set_for_test(None);
    andx::set_triage_for_test(None);
}

/// Each flag on the 10 AND positions, with the mini-jobs on every open reply: the accounting holds, every reply
/// counted proven is proven in the table, no disproof appears; `--reply-order hard` returns the same open replies with
/// the same priors, hardest first; `--reply-start-pn` changes only the priors of replies without a table entry, to
/// numbers from 1 to 1 + K (hardest highest); `--reply-skip-below` leaves every skipped reply explicit and adds only
/// skipped replies to the explicit set; `--reply-jobs-order easy` runs the jobs easiest first. The top tree's job
/// settings (give-up, total, final jobs) keep the accounting with every flag at once.
#[test]
fn each_flag_keeps_the_accounting() {
    let _g = serial();
    let ps = and_positions(10);
    assert!(ps.len() >= 8, "only {} AND positions", ps.len());
    let (mut skipped_all, mut extra_all, mut easy_diff, mut started_all) = (0usize, 0usize, 0usize, 0usize);
    for (p, att) in &ps {
        let sc = scores_of(p, *att);
        let rs = sym_replies(p);
        let (off, _, roff) = stage(p, *att, 20_000, JOBS, Some(SCORE), true);
        let (oo, on, oc, od, ot, _) = replies_of(off);
        let roff = roff.unwrap();
        assert!(!od);
        assert_eq!(oc as usize + oo.len(), on as usize);
        let off_set: Vec<u16> = oo.iter().map(|x| x.0).collect();
        let check = |out: Outcome, tt: &Table, what: &str| -> Replies {
            let r = replies_of(out);
            let (o, n, c, d, t, _) = r.clone();
            assert!(!d, "{} {what}: a disproof", line(p));
            assert_eq!((n, t), (on, ot), "{} {what}", line(p));
            assert_eq!(c as usize + o.len(), n as usize, "{} {what}: replies not accounted for", line(p));
            // every reply not explicit is proven in the table (a proof of its own position)
            for &m in &rs {
                if !o.iter().any(|x| x.0 == m) {
                    assert!(matches!(prior(tt, &with_reply(p, m), *att, 10), Prior::Proven(_)), "{} {what}: {} counted proven", line(p), cell_name(m as usize));
                }
            }
            for x in &o {
                if let Prior::Open(pn, dn) = x.1 {
                    assert!(pn >= 1 && pn < INF && dn >= 1 && dn < INF, "{} {what}: {:?}", line(p), x.1);
                }
            }
            r
        };
        // hardest first: the same replies with the same priors, ordered by ascending score
        let (h, tt, _) = stage(p, *att, 20_000, JOBS, Some(TriageOpts { order_hard: true, ..SCORE }), true);
        let (ho, ..) = check(h, &tt, "order hard");
        let mut a = ho.clone();
        let mut b = oo.clone();
        a.sort_by_key(|x| x.0);
        b.sort_by_key(|x| x.0);
        assert_eq!(a, b, "{}: --reply-order hard is not a permutation of the open replies", line(p));
        let s_of = |m: u16| sc[rs.iter().position(|&r| r == m).unwrap()];
        for w in ho.windows(2) {
            assert!(s_of(w[0].0) <= s_of(w[1].0), "{}: not hardest first", line(p));
        }
        // starting numbers: the same replies in the same order; only unknown priors change, to 1..=1+K. With the
        // mini-jobs every explicit reply has its job's entry, so the check runs without them too (the replies the
        // replays left have no entry)
        let k = 8u32;
        for (o, what) in [(JOBS, "start pn"), (AndxOpts::default(), "start pn, no mini-jobs")] {
            let (base, _, _) = stage(p, *att, 20_000, o, Some(SCORE), true);
            let (bo, ..) = replies_of(base);
            let (sp, tt, _) = stage(p, *att, 20_000, o, Some(TriageOpts { start_pn: k, ..SCORE }), true);
            let (so, ..) = check(sp, &tt, what);
            assert_eq!(so.iter().map(|x| x.0).collect::<Vec<_>>(), bo.iter().map(|x| x.0).collect::<Vec<_>>());
            for (x, y) in so.iter().zip(&bo) {
                match (x.1, y.1) {
                    (Prior::Open(pn, 1), Prior::Unknown) => assert!((1..=1 + k).contains(&pn)),
                    (a, b) => assert_eq!(a, b),
                }
            }
            let unk: Vec<(u16, u32)> = so.iter().zip(&bo).filter_map(|(x, y)| if let (Prior::Open(pn, 1), Prior::Unknown) = (x.1, y.1) { Some((x.0, pn)) } else { None }).collect();
            if unk.len() >= 2 {
                let hardest = unk.iter().min_by(|a, b| s_of(a.0).total_cmp(&s_of(b.0))).unwrap();
                let easiest = unk.iter().max_by(|a, b| s_of(a.0).total_cmp(&s_of(b.0))).unwrap();
                assert!(hardest.1 >= easiest.1, "{}: the hardest reply starts below the easiest", line(p));
            }
            if o == AndxOpts::default() {
                started_all += unk.len();
            }
        }
        // skip: below the median score of the replies the stage left to the mini-jobs
        let mut tried: Vec<f32> = (0..rs.len()).filter(|&k| matches!(roff.fates[k][0], fate::PROVEN | fate::FAILED | fate::MEANWHILE)).map(|k| sc[k]).collect();
        tried.sort_by(|a, b| a.total_cmp(b));
        let cut = if tried.is_empty() { 0.5 } else { tried[tried.len() / 2] };
        let (sk, tt, rsk) = stage(p, *att, 20_000, JOBS, Some(TriageOpts { skip_below: Some(cut), ..SCORE }), true);
        let (sko, ..) = check(sk, &tt, "skip");
        let rsk = rsk.unwrap();
        let skipped: Vec<u16> = (0..rs.len()).filter(|&k| rsk.fates[k][0] == fate::SKIPPED).map(|k| rs[k]).collect();
        for &m in &skipped {
            assert!(s_of(m) < cut);
            assert!(sko.iter().any(|x| x.0 == m), "{}: skipped {} is not explicit", line(p), cell_name(m as usize));
            // a reply the lookups and replays left (the same with the skip): off, it had a mini-job
            let f = roff.fates[rs.iter().position(|&r| r == m).unwrap()][0];
            assert!(matches!(f, fate::PROVEN | fate::FAILED | fate::MEANWHILE), "{}: skipped {} had fate {}", line(p), cell_name(m as usize), f as char);
        }
        let extra: Vec<u16> = sko.iter().map(|x| x.0).filter(|m| !off_set.contains(m) && !skipped.contains(m)).collect();
        assert!(extra.is_empty(), "{}: explicit with the skip, not skipped and not explicit without it: {:?}", line(p), extra.iter().map(|&m| cell_name(m as usize)).collect::<Vec<_>>());
        skipped_all += skipped.len();
        extra_all += sko.len().saturating_sub(oo.len());
        // easiest first: the jobs ran in descending score order
        let (e, tt, re) = stage(p, *att, 20_000, JOBS, Some(TriageOpts { jobs_easy: true, ..SCORE }), true);
        let (eo, ..) = check(e, &tt, "jobs easy");
        let re = re.unwrap();
        assert!(re.fates.iter().all(|f| f[0] != fate::SKIPPED));
        let e_set: Vec<u16> = eo.iter().map(|x| x.0).collect();
        easy_diff += e_set.iter().filter(|m| !off_set.contains(m)).count() + off_set.iter().filter(|m| !e_set.contains(m)).count();
        // every flag at once under the top tree's job settings
        let all = TriageOpts { order_hard: true, jobs_easy: true, skip_below: Some(cut), start_pn: k, ..SCORE };
        let (x, tt, _) = stage(p, *att, 20_000, TOPLIKE, Some(all), true);
        check(x, &tt, "all flags");
        println!("{}: {on} replies, {} explicit off; skip below {cut:.3}: {} skipped, {} explicit; easy first: {} explicit", line(p), oo.len(), skipped.len(), sko.len(), eo.len());
    }
    println!("skipped {skipped_all} replies in all, explicit set grew by {extra_all}; easiest-first changed the explicit set by {easy_diff} replies; {started_all} replies got starting numbers");
    assert!(skipped_all > 0 && started_all > 0, "the skip or the starting numbers never applied");
    andx::set_for_test(None);
    andx::set_triage_for_test(None);
}

/// Trees grown with each flag (and all at once), with the top tree's job settings scaled down, on 1 and 2 workers:
/// `validate()` passes, every expanded AND node accounts for its replies, nothing is left busy, no real disproof is
/// claimed, whatever a tree proves df-pn proves too; one worker gives the same tree twice.
#[test]
fn trees_with_the_flags_validate() {
    let _g = serial();
    let on = AndxOpts { reply_jobs: 300, reply_jobs_total: 30_000, reply_giveup: (16, 4), table_first: 8, reply_jobs_final: 3000, reply_jobs_few: 2 };
    let flags = [
        TriageOpts { order_hard: true, ..SCORE },
        TriageOpts { jobs_easy: true, ..SCORE },
        TriageOpts { skip_below: Some(0.5), ..SCORE },
        TriageOpts { start_pn: 8, ..SCORE },
        TriageOpts { order_hard: true, jobs_easy: true, skip_below: Some(0.3), start_pn: 8, ..SCORE },
    ];
    let mut ps: Vec<(Position, u64, u64)> = positions(3, 4242, true).into_iter().map(|p| (p, 30, 800)).collect();
    ps.extend(positions(2, 99, false).into_iter().map(|p| (p, 300, 500)));
    let mut proven = 0;
    for (k, (p, job, max_jobs)) in ps.iter().enumerate() {
        let att = p.to_move;
        for (f, g) in flags.iter().enumerate() {
            andx::set_for_test(Some(on));
            andx::set_triage_for_test(Some(*g));
            let threads = 1 + (k + f) % 2;
            let grow = |threads: usize| -> Tree {
                let tt = Table::with_bytes(64 << 20);
                let t = Tree::new(&p.moves(), false, att, TreeOpts { job_nodes: *job, ..Default::default() }).unwrap();
                let m = Mutex::new(t);
                let stop = AtomicBool::new(false);
                let ctl = Ctl { stop: &stop, max_jobs: *max_jobs, log: &|_s: &str| {} };
                run(&m, &tt, threads, &ctl);
                m.into_inner().unwrap()
            };
            let t = grow(threads);
            t.validate().unwrap_or_else(|e| panic!("{} flags {f}: {e}", line(p)));
            for (i, n) in t.nodes.iter().enumerate() {
                assert!(!n.busy && !n.gen_busy, "node {i} left busy");
                if !n.or && n.state == State::Expanded && n.replies_done && n.how != how::DISPROVED {
                    assert_eq!(n.n_cheap as usize + n.children.len(), n.n_replies as usize);
                    assert_eq!(n.n_replies as usize, sym_replies(&t.position(i as u32)).len());
                }
            }
            assert_ne!(t.nodes[0].dn, 0, "a real disproof claimed");
            let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
            t2.validate().unwrap();
            if threads == 1 {
                let u = grow(1);
                let strip = |t: &Tree| -> Vec<Node> {
                    t.nodes.iter().cloned().map(|mut n| {
                        n.secs = 0.0;
                        n
                    }).collect()
                };
                assert_eq!(strip(&t), strip(&u), "{} flags {f}: one worker gave two different trees", line(p));
            }
            if t.nodes[0].pn == 0 {
                proven += 1;
                let direct = Table::with_bytes(64 << 20);
                let mut d = Dfpn::new(&direct, att, job_opts());
                d.limit = 300_000;
                assert_eq!(d.solve(&mut p.clone()), Some(true), "the tree proved a position df-pn does not");
            }
            println!("{} flags {f} ({threads} workers): {} with {} nodes in {} jobs", line(p), t.root_status(), t.nodes.len(), t.jobs);
        }
    }
    println!("{proven} of {} trees proven", ps.len() * flags.len());
    assert!(proven >= ps.len(), "only {proven} trees proven");
    andx::set_for_test(None);
    andx::set_triage_for_test(None);
}
