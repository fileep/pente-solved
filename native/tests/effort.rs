//! Effort-share widening (`Tree::effort_widen`, `--effort-share`): off by default and then the run is the one the
//! tree made before; on, an OR node on the most-proving line gets its next candidate once its subtree has used
//! S x j^P MID calls, exactly as the tree activates a candidate itself, so trees grown with it stay valid, reload,
//! resume and prove only what df-pn proves.
//!
//! cargo test --release --test effort -- --test-threads=2 --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;

/// Free-rule positions from random play where the side to move has no continuous-four win but has a threat-space
/// win within 3 threats (`vct`), or has none (as in tests/ptree.rs).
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

fn job_opts() -> ProveOpts {
    TreeOpts::default().job
}

fn moves_text(p: &Position) -> String {
    p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

fn cell(s: &str) -> u16 {
    parse_cell(s).unwrap() as u16
}

/// Runs `f` on a thread with the workers' stack (df-pn recurses deep), with effort settings `eff` in force there.
fn on_big_stack<T: Send>(eff: Option<EffortOpts>, f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn_scoped(s, move || {
                set_effort_for_test(eff);
                f()
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

/// `run` on one thread (with the effort settings of the calling thread), its log lines collected.
fn run_logged(t: Tree, tt: &Table, max_jobs: u64) -> (Tree, Vec<String>) {
    let m = Mutex::new(t);
    let stop = AtomicBool::new(false);
    let logs = Mutex::new(Vec::new());
    let log = |s: &str| logs.lock().unwrap().push(s.to_string());
    let ctl = Ctl { stop: &stop, max_jobs, log: &log };
    run(&m, tt, 1, &ctl);
    (m.into_inner().unwrap(), logs.into_inner().unwrap())
}

/// The one-thread run as the tree made it before effort widening (`run`'s worker loop without the effort check):
/// take work, run it, apply it, queue sibling replays after new proofs.
fn master_run(mut t: Tree, tt: &Table, max_jobs: u64) -> Tree {
    let (att, o) = (t.attacker, t.o.clone());
    let stop = AtomicBool::new(false);
    let mut d = Dfpn::new(tt, att, o.job.clone());
    d.stop = Some(&stop);
    let mut pending: Vec<(u32, Act, Input)> = Vec::new();
    let mut started = 0u64;
    loop {
        let job = match pending.pop() {
            Some(j) => j,
            None => {
                if started >= max_jobs || t.nodes[0].decided() {
                    break;
                }
                let Some(j) = t.take_work(tt) else { break };
                started += 1;
                j
            }
        };
        let (i, act, input) = job;
        let out = execute(&mut d, tt, &o, att, input, &stop);
        let proved = matches!(out, Outcome::Eval { r: Some(true), .. } | Outcome::Push { .. });
        let pushed: Vec<u32> = if let Outcome::Push { proven, .. } = &out { proven.clone() } else { vec![i] };
        t.apply(i, act, out, tt);
        if proved {
            for c in pushed {
                if let Some(inp) = t.push_targets(c) {
                    pending.push((c, Act::Push, inp));
                }
            }
        }
    }
    t
}

/// A tree's nodes with the seconds (wall time, which varies run to run) cleared.
fn untimed(t: &Tree) -> Vec<Node> {
    t.nodes.iter().cloned().map(|mut n| {
        n.secs = 0.0;
        n
    }).collect()
}

/// Structural invariants (as tests/ptree.rs checks them): OR children follow the candidate list, every reply class
/// is accounted for, nothing is left held, `validate` passes and a reload gives the same verdicts.
fn check_structure(t: &Tree) {
    for (i, n) in t.nodes.iter().enumerate() {
        assert!(!n.busy && !n.gen_busy, "node {i} left busy");
        if n.state != State::Expanded {
            continue;
        }
        if n.or {
            assert!(n.children.len() <= n.cands.len());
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

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-effort-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

/// The settings: off by default (no flag on the command line), parsed from the flags, and a test's settings hold
/// on its own thread only.
#[test]
fn settings_come_from_the_flags() {
    let a = |s: &str| s.split(' ').map(String::from).collect::<Vec<_>>();
    assert_eq!(EffortOpts::default(), EffortOpts { share: 0, pow: 2, every: 32 });
    assert_eq!(EffortOpts::from_args(&a("pente dfpn-tree --free")), EffortOpts::default());
    assert_eq!(EffortOpts::from_args(&a("pente dfpn-tree --effort-share 1000000")), EffortOpts { share: 1_000_000, pow: 2, every: 32 });
    assert_eq!(EffortOpts::from_args(&a("x --effort-share 5 --effort-pow 3 --effort-every 8")), EffortOpts { share: 5, pow: 3, every: 8 });
    assert_eq!(EffortOpts::from_args(&a("x --effort-share 5 --effort-every 0")).every, 1);
    // the test binary's command line has no --effort-share: off
    assert_eq!(on_big_stack(None, effort_opts), EffortOpts::default());
    let on = EffortOpts { share: 7, pow: 1, every: 3 };
    assert_eq!(on_big_stack(Some(on), effort_opts), on);
    assert_eq!(on_big_stack(None, effort_opts).share, 0);
}

/// Off (the default): `run` on one thread grows exactly the tree the run made before effort widening (node for
/// node, jobs and MID calls), on threat-space and harder positions; and `effort_widen` does nothing. On with a
/// share too large to reach, the run is the same too (the check runs but never activates).
#[test]
fn off_by_default_runs_as_before() {
    let mut ps: Vec<(Position, u64, u64)> = positions(4, 4242, true).into_iter().map(|p| (p, 30, 400)).collect();
    ps.extend(positions(2, 99, false).into_iter().map(|p| (p, 300, 200)));
    assert!(ps.len() >= 5);
    let never = EffortOpts { share: u64::MAX / 4, pow: 2, every: 1 };
    for (p, job, max_jobs) in &ps {
        let att = p.to_move;
        let o = TreeOpts { job_nodes: *job, ..Default::default() };
        let (before, off, (unreached, logs)) = on_big_stack(None, || {
            let tt = Table::with_bytes(64 << 20);
            let before = master_run(Tree::new(&p.moves(), false, att, o.clone()).unwrap(), &tt, *max_jobs);
            let tt = Table::with_bytes(64 << 20);
            let (mut off, logs) = run_logged(Tree::new(&p.moves(), false, att, o.clone()).unwrap(), &tt, *max_jobs);
            assert!(logs.iter().all(|l| !l.contains("effort") && !l.contains("EffortWiden")), "the default run logged effort widening");
            let n = off.nodes.len();
            assert!(off.effort_widen(&tt).is_empty() && off.nodes.len() == n, "effort_widen acted while off");
            set_effort_for_test(Some(never));
            let tt = Table::with_bytes(64 << 20);
            let unreached = run_logged(Tree::new(&p.moves(), false, att, o.clone()).unwrap(), &tt, *max_jobs);
            (before, off, unreached)
        });
        println!("{}: {} after {} jobs, {} nodes", moves_text(p), before.root_status(), before.jobs, before.nodes.len());
        assert_eq!(untimed(&off), untimed(&before), "{}: the default run differs from the run before effort widening", moves_text(p));
        assert_eq!((off.jobs, off.calls), (before.jobs, before.calls));
        assert_eq!(untimed(&unreached), untimed(&before), "{}: an unreached share changed the run", moves_text(p));
        assert!(logs.iter().any(|l| l.starts_with("effort-share widening")) && !logs.iter().any(|l| l.contains("EffortWiden")));
    }
}

/// A one-stone tree with Player 2 attacking (an OR root) expanded with five candidates: three children.
fn or_root(tt: &Table) -> Tree {
    let mut t = Tree::new(&[CENTER], false, 2, TreeOpts::default()).unwrap();
    assert!(t.nodes[0].or);
    let cands = ["K11", "L11", "K12", "L12", "M12"].iter().map(|&s| cell(s)).collect();
    t.apply(0, Act::ExpandOr, Outcome::Cands { cands, width: 24, secs: 0.0 }, tt);
    assert_eq!((t.nodes[0].cands.len(), t.nodes[0].children.len()), (5, 3));
    t
}

/// With a tiny share, a 3-child OR node gains its 4th child once its subtree has used S x 1^2 calls, its 5th
/// after S x 2^2, one per call, each the next candidate with its prior from the table; `validate` passes and
/// the tree reloads node for node.
#[test]
fn tiny_share_adds_the_next_candidate() {
    let tt = Table::with_bytes(16 << 20);
    let mut t = or_root(&tt);
    let o = EffortOpts { share: 1000, pow: 2, every: 1 };
    let kids = t.nodes[0].children.clone();
    for &c in &kids {
        t.nodes[c as usize].calls = 300;
    }
    assert_eq!(t.subtree_calls()[0], 900);
    assert!(t.effort_widen_with(&tt, &o).is_empty(), "widened below the threshold");
    t.nodes[kids[0] as usize].calls = 400;
    let l = t.effort_widen_with(&tt, &o);
    println!("{l:?}");
    assert_eq!(l, vec!["EffortWiden or [(root)]: +L12 (4/5) after 1000 calls".to_string()]);
    assert_eq!(t.nodes[0].children.len(), 4);
    let c = t.nodes[0].children[3];
    assert_eq!((t.nodes[c as usize].mv, t.nodes[c as usize].state, t.nodes[c as usize].or), (cell("L12"), State::Fresh, false));
    // the next one needs 1000 x 2^2
    assert!(t.effort_widen_with(&tt, &o).is_empty());
    t.nodes[c as usize].calls = 2999;
    assert!(t.effort_widen_with(&tt, &o).is_empty());
    t.nodes[c as usize].calls = 3000;
    // the last candidate's position is proven in the table: the new child is proven, and the root through it
    let mut q = t.position(0);
    q.make(cell("M12") as usize);
    put_proof(&tt, &q, 2, NOMOVE);
    let l = t.effort_widen_with(&tt, &o);
    assert_eq!(l, vec!["EffortWiden or [(root)]: +M12 (5/5) after 4000 calls".to_string()]);
    let c5 = t.nodes[0].children[4];
    assert_eq!((t.nodes[c5 as usize].pn, t.nodes[c5 as usize].how), (0, how::TABLE));
    assert_eq!((t.nodes[0].pn, t.nodes[0].how), (0, how::TREE));
    assert!(tt.get(table_key(&t.position(0), 2)).is_some_and(|e| e.pn == 0), "the tree proof was not written to the table");
    // nothing left to add
    t.nodes[c5 as usize].calls = 1 << 40;
    assert!(t.effort_widen_with(&tt, &o).is_empty());
    t.validate().unwrap();
    let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
    assert_eq!(t2.nodes, t.nodes);
    // pow 1 and or_start: j = children - or_start + 1, at least 1
    let mut t = or_root(&tt);
    t.o.or_start = 5;
    let kids = t.nodes[0].children.clone();
    t.nodes[kids[0] as usize].calls = 10;
    assert_eq!(t.effort_widen_with(&tt, &EffortOpts { share: 10, pow: 1, every: 1 }).len(), 1);
    assert_eq!(t.effort_widen_with(&tt, &EffortOpts { share: 10, pow: 1, every: 1 }).len(), 1);
    assert_eq!(t.nodes[0].children.len(), 5);
}

/// A decided node (proven or disproved), a node being widened (`gen_busy`), a leaf and an AND node are never
/// widened, whatever their subtree used.
#[test]
fn decided_nodes_are_never_widened() {
    let tt = Table::with_bytes(16 << 20);
    let o = EffortOpts { share: 1, pow: 2, every: 1 };
    // proven through a child
    let mut t = or_root(&tt);
    let c = t.nodes[0].children[1];
    t.apply(c, Act::Eval, Outcome::Eval { r: Some(true), pn: 0, dn: INF, universal: false, how: how::JOB, calls: 1 << 30, secs: 0.0, interrupted: false }, &tt);
    assert_eq!(t.nodes[0].pn, 0);
    assert!(t.effort_widen_with(&tt, &o).is_empty() && t.nodes[0].children.len() == 3);
    // disproved
    let mut t = or_root(&tt);
    let c0 = t.nodes[0].children[0] as usize;
    t.nodes[c0].calls = 1 << 30;
    (t.nodes[0].pn, t.nodes[0].dn, t.nodes[0].how) = (INF, 0, how::DISPROVED);
    assert!(t.effort_widen_with(&tt, &o).is_empty() && t.nodes[0].children.len() == 3);
    // a wider candidate list on the way
    let mut t = or_root(&tt);
    let c0 = t.nodes[0].children[0] as usize;
    t.nodes[c0].calls = 1 << 30;
    t.nodes[0].gen_busy = true;
    assert!(t.effort_widen_with(&tt, &o).is_empty() && t.nodes[0].children.len() == 3);
    t.nodes[0].gen_busy = false;
    assert_eq!(t.effort_widen_with(&tt, &o).len(), 1);
    // a leaf (not expanded), and an AND root
    let mut t = Tree::new(&[CENTER], false, 2, TreeOpts::default()).unwrap();
    t.nodes[0].calls = 1 << 30;
    assert!(t.effort_widen_with(&tt, &o).is_empty() && t.nodes.len() == 1);
    let mut t = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap();
    assert!(!t.nodes[0].or);
    t.nodes[0].calls = 1 << 30;
    assert!(t.effort_widen_with(&tt, &o).is_empty() && t.nodes.len() == 1);
}

/// On grown trees: one call widens only OR nodes on the most-proving line (each by one candidate, the next in its
/// list), never a decided one, and leaves every other node as it was; the tree still validates.
#[test]
fn only_the_most_proving_line_is_widened() {
    let mut seen = 0;
    for p in positions(4, 99, false).iter().chain(positions(4, 4242, true).iter()) {
        let att = p.to_move;
        let r = on_big_stack(None, || {
            let tt = Table::with_bytes(64 << 20);
            let o = TreeOpts { job_nodes: 300, ..Default::default() };
            let (t, _) = run_logged(Tree::new(&p.moves(), false, att, o).unwrap(), &tt, 40);
            if t.nodes[0].decided() {
                return None;
            }
            let line = t.most_proving();
            let mut t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
            assert_eq!(t2.nodes, t.nodes);
            let logs = t2.effort_widen_with(&tt, &EffortOpts { share: 1, pow: 2, every: 1 });
            Some((t, t2, line, logs))
        });
        let Some((t, t2, line, logs)) = r else { continue };
        let mut widened = 0;
        for (i, (a, b)) in t.nodes.iter().zip(&t2.nodes).enumerate() {
            if !line.contains(&(i as u32)) {
                // off the line: untouched (its numbers too)
                assert_eq!(a, b, "node {i} ({}) off the most-proving line changed", t.line(i as u32));
                continue;
            }
            if a.children.len() == b.children.len() {
                continue;
            }
            widened += 1;
            assert!(line.contains(&(i as u32)) && a.or && a.state == State::Expanded && !a.decided(), "node {i} ({}) widened off the line", t.line(i as u32));
            assert_eq!(b.children.len(), a.children.len() + 1);
            assert_eq!(t2.nodes[*b.children.last().unwrap() as usize].mv, a.cands[a.children.len()]);
        }
        assert_eq!(widened, logs.len());
        assert_eq!(t2.nodes.len(), t.nodes.len() + widened);
        t2.validate().unwrap();
        println!("{}: line of {} nodes, {widened} widened: {logs:?}", moves_text(p), line.len());
        if widened > 0 {
            seen += 1;
        }
    }
    assert!(seen >= 2, "only {seen} trees had a node to widen");
}

/// Trees grown with a tiny share (widening on almost every check) keep their structure, save and reload node for
/// node (with the proofs file), and resume (the flags given again) to the same verdict df-pn reaches: whatever the
/// tree proves, df-pn with a large budget proves too, and no real disproof is claimed.
#[test]
fn save_and_resume_round_trip() {
    let eff = EffortOpts { share: 200, pow: 2, every: 2 };
    let mut ps: Vec<(Position, u64)> = positions(4, 4242, true).into_iter().map(|p| (p, 30)).collect();
    ps.extend(positions(3, 99, false).into_iter().map(|p| (p, 300)));
    let (mut done, mut widenings) = (0, 0);
    for (k, (p, job)) in ps.iter().enumerate() {
        let att = p.to_move;
        let (t, t3, w, direct) = on_big_stack(Some(eff), || {
            let tt = Table::with_bytes(64 << 20);
            let o = TreeOpts { job_nodes: *job, ..Default::default() };
            let (t, logs) = run_logged(Tree::new(&p.moves(), false, att, o).unwrap(), &tt, 30);
            let w = logs.iter().filter(|l| l.contains("EffortWiden")).count();
            check_structure(&t);
            let path = tmp(&format!("tree{k}.txt"));
            let ppath = tmp(&format!("proofs{k}.bin"));
            t.save(&path).unwrap();
            save_tree_proofs(&tt, &ppath, false, att).unwrap();
            let t2 = Tree::load(&path, t.o.clone()).unwrap();
            assert_eq!(t2.nodes, t.nodes, "the reloaded tree differs");
            assert_eq!(t2.to_text(), t.to_text());
            let tt2 = Table::with_bytes(64 << 20);
            assert!(load_tree_proofs(&tt2, &ppath, false).unwrap().complete);
            let (t3, logs3) = run_logged(t2, &tt2, 1500);
            check_structure(&t3);
            for f in [&path, &ppath] {
                let _ = std::fs::remove_file(f);
                let _ = std::fs::remove_file(format!("{f}.meta"));
            }
            let w = w + logs3.iter().filter(|l| l.contains("EffortWiden")).count();
            let dt = Table::with_bytes(64 << 20);
            let mut d = Dfpn::new(&dt, att, job_opts());
            d.limit = 300_000;
            (t, t3, w, d.solve(&mut p.clone()))
        });
        println!("{}: {} nodes after 30 pieces; resumed: {} after {} jobs, {} nodes; {w} effort widenings; direct df-pn {direct:?}", moves_text(p), t.nodes.len(), t3.root_status(), t3.jobs, t3.nodes.len());
        assert!(t3.jobs >= t.jobs);
        assert_ne!(t3.nodes[0].dn, 0, "a real disproof claimed");
        if t3.nodes[0].pn == 0 {
            assert_eq!(direct, Some(true), "the tree proved a position df-pn does not");
        }
        widenings += w;
        if !t.nodes[0].decided() {
            done += 1;
        }
    }
    assert!(done >= 2, "only {done} trees were still open when saved");
    assert!(widenings > 0, "no effort widening happened");
}

/// Several workers with a tiny share (a widening check after every applied piece, while the other worker's job is
/// in flight under the same nodes): the trees keep their structure (nothing left held, OR children a prefix of the
/// candidates, every reply accounted for), never claim a real disproof, and prove only what direct df-pn proves.
#[test]
fn multithreaded_widened_trees_are_sound() {
    let eff = EffortOpts { share: 50, pow: 2, every: 1 };
    let mut ps: Vec<(Position, u64, u64)> = positions(5, 4242, true).into_iter().map(|p| (p, 30, 1500)).collect();
    ps.extend(positions(3, 99, false).into_iter().map(|p| (p, 300, 600)));
    let (mut proven, mut widenings) = (0, 0);
    for (p, job, max_jobs) in &ps {
        let att = p.to_move;
        let (t, w) = on_big_stack(Some(eff), || {
            let tt = Table::with_bytes(64 << 20);
            let o = TreeOpts { job_nodes: *job, ..Default::default() };
            let m = Mutex::new(Tree::new(&p.moves(), false, att, o).unwrap());
            let stop = AtomicBool::new(false);
            let logs = Mutex::new(Vec::new());
            let log = |s: &str| logs.lock().unwrap().push(s.to_string());
            run(&m, &tt, 2, &Ctl { stop: &stop, max_jobs: *max_jobs, log: &log });
            let w = logs.lock().unwrap().iter().filter(|l| l.contains("EffortWiden")).count();
            (m.into_inner().unwrap(), w)
        });
        check_structure(&t);
        assert_ne!(t.nodes[0].dn, 0, "a real disproof claimed");
        println!("{}: {} with {} nodes in {} jobs, {w} effort widenings", moves_text(p), t.root_status(), t.nodes.len(), t.jobs);
        widenings += w;
        if t.nodes[0].pn != 0 {
            continue;
        }
        proven += 1;
        let direct = on_big_stack(None, || {
            let dt = Table::with_bytes(64 << 20);
            let mut d = Dfpn::new(&dt, att, job_opts());
            d.limit = 300_000;
            d.solve(&mut p.clone())
        });
        assert_eq!(direct, Some(true), "the tree proved a position df-pn does not");
    }
    println!("{proven} of {} trees proven, {widenings} effort widenings", ps.len());
    assert!(widenings > 0, "no effort widening happened");
    assert!(proven >= 4, "only {proven} trees proven");
}

/// Proven trees grown with effort widening pass the zone-free check (every legal reply at every AND node of the
/// proof is an explicit child or re-proved independently).
#[test]
fn widened_proven_trees_pass_the_zone_free_check() {
    let eff = EffortOpts { share: 100, pow: 2, every: 1 };
    let mut checked = 0;
    for p in positions(8, 4242, true) {
        let att = p.to_move;
        let (t, w) = on_big_stack(Some(eff), || {
            let tt = Table::with_bytes(64 << 20);
            let o = TreeOpts { job_nodes: 30, ..Default::default() };
            let (t, logs) = run_logged(Tree::new(&p.moves(), false, att, o).unwrap(), &tt, 1500);
            (t, logs.iter().filter(|l| l.contains("EffortWiden")).count())
        });
        let ne = t.nodes.iter().filter(|n| n.state == State::Expanded).count();
        if t.nodes[0].pn != 0 || ne == 0 || t.nodes.len() > 80 {
            continue;
        }
        check_structure(&t);
        let mut c = CheckOpts::new(10, 5, 200_000);
        c.threads = 1;
        let r = on_big_stack(None, || t.verify(&c));
        println!("{}: {} nodes, {w} effort widenings; {}/{} re-proved, refuted {:?}, unconfirmed {:?}", moves_text(&p), t.nodes.len(), r.confirmed, r.checked, r.refuted, r.unconfirmed);
        assert!(r.verified(), "a proof grown with effort widening is not verified");
        checked += 1;
        if checked >= 2 {
            break;
        }
    }
    assert!(checked >= 2, "only {checked} proven trees to check");
}
