//! The job-level proof tree (src/ptree.rs): its proofs agree with direct df-pn, survive the zone-free checker at
//! every AND node, and its files round-trip.
//!
//! cargo test --release --test ptree -- --test-threads=3 --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;

/// Free-rule positions from random play where the side to move has no continuous-four win but has a
/// threat-space win within 3 threats (`vct`), or has none (harder, as in the tactical bench): small tactical
/// proofs with quiet defender nodes in them. Chosen with the fours-only solvers (no capture threats), so the set
/// is the one the tree was first reviewed on; the jobs and checkers then run as they are configured.
fn tactical_positions(n: usize, seed: u64) -> Vec<Position> {
    positions(n, seed, true)
}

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

/// The two selections a tree can run with: the one before 30 November (`TreeOpts::default`) and the prices of
/// 30 November (`TreeOpts::new_prices`, `dfpn-tree --tree-prices new`).
fn price_sets() -> [(&'static str, TreeOpts); 2] {
    [("old prices", TreeOpts::default()), ("new prices", TreeOpts::new_prices())]
}

/// A tree on `p` with `att` attacking, grown on one thread with jobs of `job_nodes` MID calls (tiny, so it has
/// to expand; AND leaves get the same budget) for at most `max_jobs` pieces of work.
fn grow(p: &Position, att: u8, job_nodes: u64, max_jobs: u64, tt: &Table) -> Tree {
    grow_on(p, att, job_nodes, max_jobs, tt, 1, &TreeOpts::default())
}

fn grow_on(p: &Position, att: u8, job_nodes: u64, max_jobs: u64, tt: &Table, threads: usize, base: &TreeOpts) -> Tree {
    let o = TreeOpts { job_nodes, and_job_nodes: job_nodes, ..base.clone() };
    let t = Tree::new(&p.moves(), false, att, o).unwrap();
    let m = Mutex::new(t);
    let stop = AtomicBool::new(false);
    let ctl = Ctl { stop: &stop, max_jobs, log: &|_s: &str| {} };
    run(&m, tt, threads, &ctl);
    m.into_inner().unwrap()
}

fn expanded_nodes(t: &Tree) -> usize {
    t.nodes.iter().filter(|n| n.state == State::Expanded).count()
}

/// Structural invariants of any tree: AND nodes account for every reply class, OR children follow the
/// candidate list, nothing is left busy, and proven expanded nodes are proven by their children.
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
            let pos = t.position(i as u32);
            assert_eq!(n.n_replies as usize, sym_replies(&pos).len());
            if n.how == how::TREE {
                assert!(n.children.iter().all(|&c| t.nodes[c as usize].pn == 0));
            }
        }
    }
    // the loader's checks hold, and a reload re-derives the same verdicts from the children
    t.validate().unwrap();
    let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
    for (i, (a, b)) in t.nodes.iter().zip(&t2.nodes).enumerate() {
        assert_eq!((a.pn == 0, a.dn == 0), (b.pn == 0, b.dn == 0), "node {i} ({}): verdict changed on reload", t.line(i as u32));
    }
}

/// On small tactical positions (the side to move attacking, and the position after its first proof move with
/// the defender to move), a tree of tiny jobs reaches the same verdict as one direct df-pn search: whatever the
/// tree proves, df-pn with a large budget proves too, the tree proves (nearly) all that df-pn proves, and it
/// never claims a real disproof. Threat-space positions get 30-call jobs, harder ones 300-call jobs. Both price
/// sets are checked on the same roots.
#[test]
fn tree_agrees_with_direct_dfpn() {
    let mut ps: Vec<(Position, u64, u64)> = tactical_positions(6, 4242).into_iter().map(|p| (p, 30, 1500)).collect();
    ps.extend(positions(4, 99, false).into_iter().map(|p| (p, 300, 800)));
    assert!(ps.len() >= 9, "only {} positions", ps.len());
    // the roots and their direct verdicts
    let mut cases: Vec<(usize, Position, u8, u64, u64, Option<bool>)> = Vec::new();
    for (k, (p, job, max_jobs)) in ps.iter().enumerate() {
        let att = p.to_move;
        let direct_tt = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&direct_tt, att, job_opts());
        d.limit = 300_000;
        let direct = d.solve(&mut p.clone());
        let mut roots = vec![(p.clone(), direct)];
        if direct == Some(true) {
            if let Some(&m) = d.main_line(p, 1).first() {
                let mut q = p.clone();
                q.make(m);
                // the AND root's own direct verdict, from a fresh table
                let tt0 = Table::with_bytes(64 << 20);
                let mut d0 = Dfpn::new(&tt0, att, job_opts());
                d0.limit = 300_000;
                let dv = d0.solve(&mut q.clone());
                roots.push((q, dv));
            }
        }
        for (r, dv) in roots {
            cases.push((k, r, att, *job, *max_jobs, dv));
        }
    }
    for (name, base) in price_sets() {
        let (mut both, mut only_dfpn, mut only_tree, mut neither, mut expanded) = (0, 0, 0, 0, 0);
        for (k, r, att, job, max_jobs, dv) in &cases {
            let (k, att, job, max_jobs, dv) = (*k, *att, *job, *max_jobs, *dv);
            let tt = Table::with_bytes(64 << 20);
            let t = grow_on(r, att, job, max_jobs, &tt, 1, &base);
            check_structure(&t);
            let (nn, np) = (t.nodes.len(), t.counts().1);
            let ne = expanded_nodes(&t);
            if ne > 0 {
                expanded += 1;
            }
            let tv = t.nodes[0].pn == 0;
            println!(
                "{name}: position {k} ({} to move) {}: direct {dv:?}, tree {} with {nn} nodes ({np} proven, {ne} expanded) in {} jobs of {job}",
                if r.to_move == att { "attacker" } else { "defender" },
                r.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
                t.root_status(),
                t.jobs
            );
            assert_ne!(t.nodes[0].dn, 0, "{name}: tree claims a real disproof of a position df-pn calls {dv:?}");
            match (dv == Some(true), tv) {
                (true, true) => both += 1,
                (true, false) => only_dfpn += 1,
                (false, true) => only_tree += 1,
                (false, false) => neither += 1,
            }
        }
        println!("{name}: both proved {both}, only df-pn {only_dfpn}, only the tree {only_tree}, neither {neither}; {expanded} trees expanded");
        assert!(both >= 10, "{name}: the tree proved too few of df-pn's proofs");
        assert!(expanded >= 5, "{name}: the tiny jobs did not make the trees expand");
        assert!(only_dfpn <= 1, "{name}: the tree missed {only_dfpn} of df-pn's proofs");
        assert_eq!(only_tree, 0, "{name}: the tree proved a position df-pn with a large budget does not");
    }
}

/// Proven trees re-checked with the zone-free checker: every legal reply at every AND node of the proof (no
/// symmetry reduction) is an explicit child or is re-proved by df-pn with full-width quiet defender nodes and no
/// pass proofs (its own table); none wins at once for the defender. Trees grown with tiny jobs, so their AND
/// nodes are explicit (and their replies replayed from pass proofs, the part a checker must not take on trust).
#[test]
fn proven_trees_pass_the_zone_free_check() {
    let ps = tactical_positions(8, 4242);
    for (name, base) in price_sets() {
        zone_free_check(&ps, name, &base);
    }
}

fn zone_free_check(ps: &[Position], name: &str, base: &TreeOpts) {
    let (mut checked, mut replies) = (0, 0);
    for p in ps.iter() {
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let t = grow_on(p, att, 30, 1500, &tt, 1, base);
        let (nn, ne) = (t.nodes.len(), expanded_nodes(&t));
        if t.nodes[0].pn != 0 || ne == 0 || nn > 80 {
            continue;
        }
        let mut c = CheckOpts::new(10, 5, 200_000);
        c.threads = 1;
        let r = t.verify(&c);
        println!(
            "{name}: {}: {nn} nodes, {ne} expanded; the proof has {} OR and {} AND nodes, {} legal replies ({} explicit), {}/{} re-proved by the checker, refuted {:?}, unconfirmed {:?}",
            p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
            r.or_nodes,
            r.and_nodes,
            r.replies,
            r.by_tree,
            r.confirmed,
            r.checked,
            r.refuted,
            r.unconfirmed
        );
        assert!(r.refuted.is_empty(), "a defender reply wins at once: {:?}", r.refuted);
        assert!(r.unconfirmed.is_empty(), "positions the zone-free checker could not re-prove: {:?}", r.unconfirmed);
        assert!(r.and_nodes > 0 && r.replies > r.by_tree && r.confirmed == r.checked);
        checked += 1;
        replies += r.replies;
        if checked >= 2 {
            break;
        }
    }
    println!("{name}: {checked} proven trees checked, {replies} replies");
    assert!(checked >= 2, "{name}: only {checked} proven trees to check");
}

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-ptree-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

/// The pass positions of `t`'s expanded AND nodes that the live table holds as proven, each replayed into up to
/// 60 replies, from `live` and from a table holding only the proofs file `ppath` (reloaded as replayable
/// proofs): (live successes, file successes). Every replay that works from the live table must work from the file.
fn pass_replays(t: &Tree, live: &Table, ppath: &str) -> (usize, usize) {
    let att = t.attacker;
    let file = Table::with_bytes(64 << 20);
    assert!(load_tree_proofs(&file, ppath, false).unwrap().complete);
    let (mut nl, mut nf) = (0, 0);
    let mut d_live = Dfpn::new(live, att, job_opts());
    let mut d_file = Dfpn::new(&file, att, job_opts());
    for (i, n) in t.nodes.iter().enumerate() {
        if n.or || n.state != State::Expanded || !n.replies_done {
            continue;
        }
        let and_pos = t.position(i as u32);
        let mut tpl = and_pos.clone();
        flip_side(&mut tpl);
        if tpl.winning_move(att).is_some() || !live.get(table_key(&tpl, att)).is_some_and(|e| e.pn == 0) {
            continue;
        }
        for r in sym_replies(&and_pos).into_iter().take(60) {
            let mut q = and_pos.clone();
            q.make(r as usize);
            if q.winner != 0 || q.winning_move(att).is_some() {
                continue;
            }
            let f = d_file.replay(&mut q.clone(), &tpl, 20_000);
            let l = d_live.replay(&mut q.clone(), &tpl, 20_000);
            assert!(f || !l, "{} {}: replays from the live table but not from the reloaded proofs", t.line(i as u32), cell_name(r as usize));
            nl += l as usize;
            nf += f as usize;
        }
    }
    (nl, nf)
}

/// A tree saved mid-run reloads node for node; every proof it relies on reloads from the proofs file, as a
/// proof that can still be replayed (a pass proof replays from the file wherever it replays from the live
/// table); and the resumed tree goes on to prove the root.
#[test]
fn save_and_resume_round_trip() {
    let ps = tactical_positions(6, 4242);
    let (mut done, mut file_replays) = (0, 0);
    for p in &ps {
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let t = grow(p, att, 30, 5, &tt);
        if t.nodes[0].decided() || t.nodes.len() < 4 {
            continue;
        }
        // text round trip
        let text = t.to_text();
        let t2 = Tree::from_text(&text, t.o.clone()).unwrap();
        assert_eq!(t2.nodes, t.nodes);
        assert_eq!(t2.to_text(), text);
        assert_eq!((t2.jobs, t2.calls), (t.jobs, t.calls));
        let path = tmp(&format!("tree{done}.txt"));
        t.save(&path).unwrap();
        let t3 = Tree::load(&path, t.o.clone()).unwrap();
        assert_eq!(t3.nodes, t.nodes);
        // proofs: every proof the tree relies on is in the reloaded table
        let ppath = tmp(&format!("proofs{done}.bin"));
        let s = save_tree_proofs(&tt, &ppath, false, att).unwrap();
        let saved = s.saved;
        assert!(s.complete);
        check_proofs_meta(&ppath, false, att).unwrap();
        assert!(check_proofs_meta(&ppath, true, att).is_err() && check_proofs_meta(&ppath, false, 3 - att).is_err());
        let tt2 = Table::with_bytes(64 << 20);
        let r = load_tree_proofs(&tt2, &ppath, false).unwrap();
        assert!(r.format == 3 && r.epoch == Some(PROOF_EPOCH) && r.complete && r.stored == saved, "{r}");
        // the file records the free rule: a tournament-rule run refuses it
        assert!(load_tree_proofs(&Table::with_bytes(1 << 20), &ppath, true).is_err());
        for (i, n) in t.nodes.iter().enumerate() {
            if n.pn == 0 && n.how != how::IMMEDIATE {
                let q = t.position(i as u32);
                assert!(tt2.get(table_key(&q, att)).is_some_and(|e| e.pn == 0), "proof of node {i} ({}) not reloaded", t.line(i as u32));
            }
        }
        // resume: the reloaded tree on the reloaded proofs goes on to prove the root
        let m = Mutex::new(t3);
        let stop = AtomicBool::new(false);
        let ctl = Ctl { stop: &stop, max_jobs: 1500, log: &|_s: &str| {} };
        run(&m, &tt2, 1, &ctl);
        let t3 = m.into_inner().unwrap();
        check_structure(&t3);
        assert!(t3.jobs > t.jobs);
        assert_eq!(t3.root_status(), "proven", "the resumed tree did not finish the proof");
        // the resumed tree's pass proofs, saved and reloaded once more, replay as they do live
        let ppath2 = tmp(&format!("proofs{done}b.bin"));
        let saved2 = save_tree_proofs(&tt2, &ppath2, false, att).unwrap().saved;
        let (live, file) = pass_replays(&t3, &tt2, &ppath2);
        file_replays += file;
        println!(
            "{}: {} nodes saved and reloaded with {saved} proofs; resumed: {} after {} jobs, {} nodes; {saved2} proofs; pass proofs replayed into {live} replies from the live table, {file} from the file",
            p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
            t.nodes.len(),
            t3.root_status(),
            t3.jobs,
            t3.nodes.len()
        );
        for f in [&path, &ppath, &ppath2] {
            let _ = std::fs::remove_file(f);
            let _ = std::fs::remove_file(format!("{f}.meta"));
        }
        done += 1;
        if done >= 2 {
            break;
        }
    }
    assert!(done >= 2, "fewer than 2 positions left the tree open after 5 jobs");
    assert!(file_replays > 0, "no pass proof was replayed from a reloaded file");
}

/// The defender's reply classes are exact: one reply per class of moves a symmetry of the position maps onto
/// each other, so every legal reply's position is (up to symmetry) the position of exactly one class.
#[test]
fn reply_classes_are_exact() {
    for moves in ["K10", "K10 L11", "K10 L10", "K10 J11 H10 J10 J9 K8 J12 G11 K12", "K10 K11 L10 L11"] {
        let mv: Vec<usize> = moves.split(' ').map(|c| parse_cell(c).unwrap()).collect();
        let p = Position::from_moves(&mv, false).unwrap();
        let reps = sym_replies(&p);
        let key = |m: usize| {
            let mut q = p.clone();
            q.make(m);
            q.canon_key()
        };
        let mut rep_keys: Vec<u64> = reps.iter().map(|&m| key(m as usize)).collect();
        let n = rep_keys.len();
        rep_keys.sort_unstable();
        rep_keys.dedup();
        assert_eq!(rep_keys.len(), n, "{moves}: two classes give the same position");
        for m in p.legal_moves() {
            assert!(rep_keys.binary_search(&key(m)).is_ok(), "{moves}: reply {} has no class", cell_name(m));
        }
        println!("{moves}: {} legal replies, {} classes (stabilizer {})", p.legal_moves().len(), n, p.stabilizer().len());
    }
    // the lone centre stone: 8 symmetries, and the 54 classes of Player 2's first reply
    let p = Position::from_moves(&[CENTER], false).unwrap();
    assert_eq!(p.stabilizer().len(), 8);
    assert_eq!(sym_replies(&p).len(), 54);
}

fn cell(s: &str) -> u16 {
    parse_cell(s).unwrap() as u16
}

/// A one-stone tree: K10 played, so Player 2 is to move; attacker 1 makes the root an AND node, attacker 2 an OR
/// node.
fn one_stone(attacker: u8) -> Tree {
    Tree::new(&[CENTER], false, attacker, TreeOpts::default()).unwrap()
}

fn replies(list: Vec<(u16, Prior)>, n: u32, cheap: u32) -> Outcome {
    Outcome::Replies { replies: list, n, cheap, disproved: false, tpl_ok: true, calls: 0, secs: 0.0 }
}

/// The reply stage adds every open reply before the AND node counts as expanded. (It used to mark the node
/// expanded first and back up after each child, so a first reply already proven in the table proved the node,
/// for good, and wrote that false proof to the table.) A proof also needs the replies to add up.
#[test]
fn and_node_waits_for_every_reply() {
    let tt = Table::with_bytes(16 << 20);
    let mut t = one_stone(1);
    assert!(!t.nodes[0].or);
    let root = t.position(0);
    t.apply(0, Act::Replay, replies(vec![(cell("K11"), Prior::Proven(how::TABLE)), (cell("L11"), Prior::Unknown)], 2, 0), &tt);
    assert!(t.nodes[0].replies_done && t.nodes[0].children.len() == 2);
    assert_ne!(t.nodes[0].pn, 0, "an AND node with an open reply is proven");
    assert!(tt.get(table_key(&root, 1)).is_none(), "a proof of an AND node with an open reply was written to the table");
    // the open reply proven (by a sibling replay): now the node is proven, and its proof is in the table
    let c = t.nodes[0].children[1];
    t.apply(c, Act::Push, Outcome::Push { proven: vec![c], tried: vec![c], calls: 0, secs: 0.0 }, &tt);
    assert_eq!((t.nodes[0].pn, t.nodes[0].how), (0, how::TREE));
    assert!(tt.get(table_key(&root, 1)).is_some_and(|e| e.pn == 0));
    // replies that do not add up (3 classes, 0 proven at expansion, 2 children) never prove the node
    let tt2 = Table::with_bytes(16 << 20);
    let mut t = one_stone(1);
    t.apply(0, Act::Replay, replies(vec![(cell("K11"), Prior::Proven(how::TABLE)), (cell("L11"), Prior::Proven(how::TABLE))], 3, 0), &tt2);
    assert_ne!(t.nodes[0].pn, 0, "an AND node whose replies do not add up is proven");
    assert!(tt2.get(table_key(&root, 1)).is_none());
}

/// A small proven tree's text, for the loader tests: root AND, two replies, both proven.
fn proven_text() -> String {
    let tt = Table::with_bytes(16 << 20);
    let mut t = one_stone(1);
    t.apply(0, Act::Replay, replies(vec![(cell("K11"), Prior::Proven(how::TABLE)), (cell("L11"), Prior::Proven(how::JOB))], 2, 0), &tt);
    assert_eq!(t.nodes[0].pn, 0);
    t.to_text()
}

/// The loader refuses damaged or foreign files instead of trusting them.
#[test]
fn loader_refuses_damaged_files() {
    let text = proven_text();
    let o = TreeOpts::default();
    let t = Tree::from_text(&text, o.clone()).unwrap();
    assert_eq!(t.root_status(), "proven");
    let node_lines: Vec<&str> = text.lines().filter(|l| l.starts_with("node ")).collect();
    assert_eq!(node_lines.len(), 3);
    let refused = |s: String, why: &str| {
        let r = Tree::from_text(&s, o.clone());
        assert!(r.is_err(), "{why}: loaded");
        println!("{why}: {}", r.err().unwrap());
    };
    // cut short: no end line; or the last node line lost (count, then the replies no longer add up)
    refused(text.replace("end\n", ""), "no end line");
    refused(text.replace(&format!("{}\n", node_lines[2]), ""), "a node line lost");
    refused(text.replace(&format!("{}\n", node_lines[2]), "").replace("nodes 3", "nodes 2"), "a node line lost, count fixed");
    // a leaf claiming a proof through children, or an open node claiming a proof
    let leaf = node_lines[2].split(' ').collect::<Vec<_>>();
    let mut f = leaf.clone();
    f[7] = "4";
    refused(text.replace(node_lines[2], &f.join(" ")), "a leaf proven through children");
    let mut f = leaf.clone();
    f[7] = "0";
    refused(text.replace(node_lines[2], &f.join(" ")), "proof number 0 with how open");
    // an illegal move (the occupied centre), a wrong level, an unknown line, another epoch or format
    let centre = CENTER.to_string();
    let mut f = leaf.clone();
    f[2] = &centre;
    refused(text.replace(node_lines[2], &f.join(" ")), "an illegal move");
    let mut f = leaf.clone();
    f[3] = "0";
    refused(text.replace(node_lines[2], &f.join(" ")), "an AND child of an AND node");
    refused(text.replace("totals", "nodex 1\ntotals"), "an unknown line");
    refused(text.replace(ENGINE_EPOCH, "zf0"), "another engine epoch");
    refused(text.replace(FORMAT, "pente-ptree 1"), "format 1");
}

/// `verify` does not take the tree's word for a proof: a tree proof at an OR node with no proven child, or a
/// proven child whose move is illegal, is reported, and the check fails.
#[test]
fn verify_reports_holes_in_the_tree() {
    let c = CheckOpts::new(10, 5, 1000);
    for illegal in [false, true] {
        let mut t = one_stone(2);
        assert!(t.nodes[0].or);
        let mut child = t.nodes[0].clone();
        child.parent = 0;
        child.mv = if illegal { CENTER as u16 } else { cell("K11") };
        child.or = false;
        child.state = State::Leaf;
        (child.pn, child.dn, child.how) = if illegal { (0, INF, how::JOB) } else { (7, 3, how::OPEN) };
        let m = child.mv;
        t.nodes.push(child);
        let r = &mut t.nodes[0];
        r.state = State::Expanded;
        r.cands = vec![m];
        r.children = vec![1];
        (r.pn, r.dn, r.how) = (0, INF, how::TREE);
        let ch = t.verify(&c);
        println!("illegal {illegal}: {:?}", ch.unconfirmed);
        assert!(!ch.verified() && ch.unconfirmed.len() == 1 && ch.checked == 0);
    }
}

/// A widening holds only `gen_busy`: its result must not release another worker's hold on the node. Candidate
/// lists are used up when a wider list adds nothing, or (new prices) when the generator gives fewer moves than
/// asked for.
#[test]
fn widening_keeps_other_holds() {
    let tt = Table::with_bytes(16 << 20);
    let mut t = one_stone(2);
    // the 54 reply classes after K10 (moves that give different positions), as candidate lists of every length
    let all: Vec<u16> = sym_replies(&t.position(0));
    assert_eq!(all.len(), 54);
    let cands = |v: &[u16], width: usize| Outcome::Cands { cands: v.to_vec(), width, secs: 0.0 };
    t.apply(0, Act::ExpandOr, cands(&all[..24], 24), &tt);
    assert_eq!((t.nodes[0].cands.len(), t.nodes[0].children.len()), (24, 3));
    assert!(!t.nodes[0].exhausted, "a full list is not the end of the candidates");
    t.nodes[0].gen_busy = true;
    t.nodes[0].busy = true;
    t.apply(0, Act::Widen, cands(&all[..48], 48), &tt);
    assert!(t.nodes[0].busy && !t.nodes[0].gen_busy, "the widening released a hold it did not take");
    assert_eq!(t.nodes[0].cands.len(), 48);
    assert!(!t.nodes[0].exhausted);
    t.nodes[0].busy = false;
    // a wider list that adds nothing, though it is as long as asked for
    let mut again = all[..48].to_vec();
    again.extend_from_slice(&all[..48]);
    t.apply(0, Act::Widen, cands(&again, 96), &tt);
    assert_eq!(t.nodes[0].cands.len(), 48);
    assert!(t.nodes[0].exhausted);
    // with the new prices a list shorter than asked for is the end of the candidates, at expansion or at a
    // widening; with the earlier selection it is not
    for (new, act, n) in [(true, Act::ExpandOr, 23), (true, Act::Widen, 54), (false, Act::ExpandOr, 23), (false, Act::Widen, 54)] {
        let mut t = Tree::new(&[CENTER], false, 2, if new { TreeOpts::new_prices() } else { TreeOpts::default() }).unwrap();
        if act == Act::Widen {
            t.apply(0, Act::ExpandOr, cands(&all[..24], 24), &tt);
        }
        t.apply(0, act, cands(&all[..n], if act == Act::Widen { 96 } else { 24 }), &tt);
        assert_eq!(t.nodes[0].cands.len(), n);
        assert_eq!(t.nodes[0].exhausted, new, "{act:?}: a short list (new prices {new})");
    }
}

/// A job cut off by the stop flag leaves the leaf as it was.
#[test]
fn interrupted_job_keeps_the_leaf() {
    let tt = Table::with_bytes(16 << 20);
    let mut t = one_stone(2);
    (t.nodes[0].pn, t.nodes[0].dn) = (500, 7);
    t.nodes[0].busy = true;
    t.apply(0, Act::Eval, Outcome::Eval { r: None, pn: 1, dn: 1, universal: false, how: how::JOB, calls: 10, secs: 0.1, interrupted: true }, &tt);
    let n = &t.nodes[0];
    assert_eq!((n.pn, n.dn, n.jobs, n.state, n.busy), (500, 7, 0, State::Fresh, false));
}

/// One `rereplay_wide` case: the AND root `rm` is expanded with no pass proof in the table (every reply not won at
/// once becomes an explicit fresh child), then its pass proof is searched (`pass_limit` MID calls) and the tree
/// re-replays it. Checks: only nodes with enough fresh replies are tried; the proven replies are proven by replay
/// (and their proofs are in the table), the others are left as they were; the root is proven only when every reply
/// is; the tree validates and reloads node for node; a sample of the proven replies is re-proved by direct df-pn on
/// a fresh table; and the tree then goes on (`max_jobs` jobs of `job_nodes`) with its structure intact. Returns
/// (replies proven, explicit replies), None when the root is not a wide AND node or its pass position is not proven.
fn rereplay_case(rm: &[usize], tournament: bool, att: u8, pass_limit: u64, job_nodes: u64, max_jobs: u64) -> Option<(usize, usize)> {
    let mut t = Tree::new(rm, tournament, att, TreeOpts { job_nodes, ..Default::default() }).unwrap();
    if t.nodes[0].or {
        return None;
    }
    let tt = Table::with_bytes(64 << 20);
    let stop = AtomicBool::new(false);
    let mut d = Dfpn::new(&tt, att, t.o.job.clone());
    // the reply stage with no pass proof in the table: every reply not won at once is explicit
    let out = execute(&mut d, &tt, &t.o, att, Input::And { pos: t.position(0), force: true, repro: false }, &stop);
    t.apply(0, Act::Replay, out, &tt);
    let n_kids = t.nodes[0].children.len();
    assert_eq!(t.nodes[0].n_cheap as usize + n_kids, t.nodes[0].n_replies as usize);
    if n_kids < 20 {
        return None;
    }
    assert!(t.nodes[0].children.iter().all(|&c| t.nodes[c as usize].state == State::Fresh));
    // the pass proof arrives afterwards
    let mut tp = t.position(0);
    flip_side(&mut tp);
    let mut dp = Dfpn::new(&tt, att, job_opts());
    dp.limit = pass_limit;
    if dp.solve(&mut tp) != Some(true) {
        return None;
    }
    // too few fresh replies: nothing is tried
    assert_eq!(t.rereplay_wide(&mut d, &tt, n_kids + 1, (12, 3), 20_000, &stop, &|_s: &str| {}), (0, 0));
    let (nodes, proven) = t.rereplay_wide(&mut d, &tt, 1, (12, 3), 20_000, &stop, &|s: &str| println!("{s}"));
    assert_eq!(nodes, 1);
    let kids: Vec<u32> = t.nodes[0].children.clone();
    let proven_kids: Vec<u32> = kids.iter().copied().filter(|&c| t.nodes[c as usize].pn == 0).collect();
    assert_eq!(proven_kids.len(), proven);
    for &c in &proven_kids {
        let n = &t.nodes[c as usize];
        assert_eq!((n.how, n.state, n.wd), (how::REPLAY, State::Leaf, false), "{}", t.line(c));
        assert!(tt.get(table_key(&t.position(c), att)).is_some_and(|e| e.pn == 0), "{}: no proof in the table", t.line(c));
    }
    for &c in kids.iter().filter(|&&c| t.nodes[c as usize].pn != 0) {
        let n = &t.nodes[c as usize];
        assert_eq!((n.state, n.how), (State::Fresh, how::OPEN), "{}: a reply the re-replay did not prove was changed", t.line(c));
    }
    let last = rm[rm.len() - 1];
    let mean = |v: Vec<i32>| if v.is_empty() { 0.0 } else { v.iter().sum::<i32>() as f64 / v.len() as f64 };
    let dist = |open: bool| mean(kids.iter().filter(|&&c| (t.nodes[c as usize].pn != 0) == open).map(|&c| cheb(t.nodes[c as usize].mv as usize, last)).collect());
    println!(
        "{}: {proven}/{n_kids} replies proven by the re-replay; mean distance from the last move: proven {:.1}, not proven {:.1}",
        rm.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
        dist(false),
        dist(true)
    );
    // proven only when every reply is
    let all = kids.iter().all(|&c| t.nodes[c as usize].pn == 0);
    assert_eq!(t.nodes[0].pn == 0, all);
    // valid, and the save/load round trip is equal
    t.validate().unwrap();
    let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
    assert_eq!(t2.nodes, t.nodes);
    // the replayed replies are real proofs: a sample re-proved by direct df-pn on a fresh table
    for &c in proven_kids.iter().step_by((proven_kids.len() / 6).max(1)).take(6) {
        let own = Table::with_bytes(64 << 20);
        let mut dc = Dfpn::new(&own, att, job_opts());
        dc.limit = 300_000;
        assert_eq!(dc.solve(&mut t.position(c)), Some(true), "{}: a re-replayed reply is not re-proved", t.line(c));
    }
    // the tree goes on from there: its structure holds, and the root is proven only through all its replies
    let m2 = Mutex::new(t);
    let ctl = Ctl { stop: &stop, max_jobs, log: &|_s: &str| {} };
    run(&m2, &tt, 1, &ctl);
    let t = m2.into_inner().unwrap();
    check_structure(&t);
    println!("  then {} after {} jobs, {} nodes", t.root_status(), t.jobs, t.nodes.len());
    Some((proven, n_kids))
}

/// `Tree::rereplay_wide` on an AND node whose replies all became explicit because its pass proof was not in the
/// table at expansion (as with a `LOADED` pass proof before replays took them as hints). Once the pass proof is in,
/// the re-replay proves fresh replies (far ones first) by replay only (`rereplay_case`). Roots: the 18-stone
/// tournament position of tests/proofs_reload.rs with a far Player 1 stone added (its pass proof is a real tree,
/// so the replies near the stones fail and the node stays open), and AND roots after the first proof move of
/// threat-space positions (pass proofs that are continuous-four wins).
#[test]
fn rereplay_wide_proves_only_by_replay() {
    let mv: Vec<usize> = "K10 O16 E15 D15 P16 C16 J9 C17 B15 J10 H9 D17 C14 E18 E17 J11 Q16 N16".split(' ').map(|c| parse_cell(c).unwrap()).collect();
    let p = Position::from_moves(&mv, true).unwrap();
    let stones = p.moves();
    let far = p.legal_moves().into_iter().max_by_key(|&c| stones.iter().map(|&s| cheb(c, s)).min().unwrap_or(99)).unwrap();
    let mut rm = mv.clone();
    rm.push(far);
    let (k, n) = rereplay_case(&rm, true, p.to_move, 100_000, 2000, 60).expect("the tournament case is a wide AND root with a proven pass position");
    assert!(k > 10 && k < n, "the re-replay proved {k} of {n} replies: expected the far ones only");
    let mut done = 0;
    for p in &tactical_positions(6, 4242) {
        let att = p.to_move;
        let scratch = Table::with_bytes(64 << 20);
        let mut d0 = Dfpn::new(&scratch, att, job_opts());
        d0.limit = 300_000;
        if d0.solve(&mut p.clone()) != Some(true) {
            continue;
        }
        let Some(&m) = d0.main_line(p, 1).first() else { continue };
        let mut rm = p.moves();
        rm.push(m);
        if let Some((k, _)) = rereplay_case(&rm, false, att, 300_000, 30, 300) {
            assert!(k > 0, "the re-replay proved no reply");
            done += 1;
            if done >= 2 {
                break;
            }
        }
    }
    assert!(done >= 1, "no threat-space position gave a wide AND root with a provable pass position");
}

/// Trees grown by 3 workers at once: the structure holds (no AND node proven with an open reply, every reply
/// accounted for, nothing left held), a reload gives the same verdicts, whatever the tree proves df-pn proves
/// too, and the small proven trees pass the zone-free check. Run on its own (it uses 3 threads):
/// cargo test --release --test ptree multithreaded -- --test-threads=1
#[test]
fn multithreaded_trees_are_sound() {
    // threat-space positions with 30-call jobs, and the harder ones with 300-call jobs (bigger trees, so the
    // workers really run side by side under the same AND nodes)
    let mut ps: Vec<(Position, u64, u64)> = tactical_positions(6, 4242).into_iter().map(|p| (p, 30, 1500)).collect();
    ps.extend(positions(4, 99, false).into_iter().map(|p| (p, 300, 800)));
    for (name, base) in price_sets() {
        println!("{name}:");
        multithreaded_trees(&ps, &base);
    }
}

fn multithreaded_trees(ps: &[(Position, u64, u64)], base: &TreeOpts) {
    let (mut proven, mut verified, mut biggest) = (0, 0, 0);
    for (p, job, max_jobs) in ps {
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let t = grow_on(p, att, *job, *max_jobs, &tt, 3, base);
        biggest = biggest.max(t.nodes.len());
        check_structure(&t);
        assert_ne!(t.nodes[0].dn, 0, "a real disproof claimed");
        let (nn, ne) = (t.nodes.len(), expanded_nodes(&t));
        println!("{}: {} with {nn} nodes ({ne} expanded) in {} jobs", p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "), t.root_status(), t.jobs);
        if t.nodes[0].pn != 0 {
            continue;
        }
        proven += 1;
        let direct_tt = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&direct_tt, att, job_opts());
        d.limit = 300_000;
        assert_eq!(d.solve(&mut p.clone()), Some(true), "the tree proved a position df-pn does not");
        if ne > 0 && nn <= 80 && verified < 2 {
            let mut c = CheckOpts::new(10, 5, 200_000);
            c.threads = 1;
            let r = t.verify(&c);
            println!("  verify: {} AND nodes, {} replies ({} explicit), {}/{} re-proved, refuted {:?}, unconfirmed {:?}", r.and_nodes, r.replies, r.by_tree, r.confirmed, r.checked, r.refuted, r.unconfirmed);
            // nothing refuted, and whatever the shared-table checker left unconfirmed is re-proved alone
            let left = recheck_alone(&t, &r.unconfirmed);
            if !r.unconfirmed.is_empty() {
                println!("  re-checked alone: {} of {} re-proved", r.unconfirmed.len() - left.len(), r.unconfirmed.len());
            }
            assert!(r.root_proven && r.refuted.is_empty() && left.is_empty(), "refuted {:?}, unconfirmed even alone {left:?}", r.refuted);
            verified += 1;
        }
    }
    println!("{proven} of {} trees proven, {verified} verified; the biggest tree has {biggest} nodes", ps.len());
    assert!(proven >= 7, "only {proven} trees proven");
}

/// `verify`'s unconfirmed positions (lines from the tree's root, as `verify` prints them), each re-checked alone by
/// the same zone-free, pass-free, fours-only checker with a fresh table and 1M MID calls, at width 6 and then 10
/// (widening by 5). The checker of `verify` shares one table across all its positions and stops at 200,000 calls,
/// so a real win can stay unconfirmed there: in one 3-thread tree of K10 L11 K11 M10 M12 N9 L9 M9 O9 L10 P9 J12,
/// the reply line N9 M9 Q9 R9 N8 M9 (`pente dfpn` at width 10 from a fresh table: 225,533 calls; at width 6 it is
/// re-proved at once). Returns the lines still not re-proved; a line with a note (not proven in the tree, an
/// illegal move, the wrong side to move) is one of them.
fn recheck_alone(t: &Tree, unconfirmed: &[String]) -> Vec<String> {
    let att = t.attacker;
    let mut left = Vec::new();
    for l in unconfirmed {
        let mut q = t.position(0);
        let mut ok = true;
        for w in l.split(' ').filter(|w| !w.is_empty() && *w != "(root)") {
            if w == "pass" {
                flip_side(&mut q);
                continue;
            }
            match parse_cell(w) {
                Some(c) if q.is_legal(c) => q.make(c),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        let proved = ok
            && (q.winner == att
                || (q.winner == 0
                    && [(6, 0), (10, 5)].iter().any(|&(w, widen)| {
                        let c = CheckOpts::new(w, widen, 1_000_000);
                        let own = Table::with_bytes(c.table_bytes);
                        let mut d = Dfpn::new(&own, att, c.opts.clone());
                        d.limit = c.nodes;
                        d.solve(&mut q.clone()) == Some(true)
                    })));
        if !proved {
            left.push(l.clone());
        }
    }
    left
}

/// `recheck_alone` re-proves the reply the shared-table checker once left unconfirmed in
/// `multithreaded_trees_are_sound` (a real win, just past its 200,000 calls), and keeps lines with notes or illegal
/// moves.
#[test]
fn recheck_alone_reproves_budget_misses() {
    let root: Vec<usize> = "K10 L11 K11 M10 M12 N9 L9 M9 O9 L10 P9 J12".split(' ').map(|s| parse_cell(s).unwrap()).collect();
    let t = Tree::new(&root, false, 1, TreeOpts::default()).unwrap();
    let lines = vec!["N9 M9 Q9 R9 N8 M9".to_string(), "K10 (not proven in the tree)".to_string()];
    assert_eq!(recheck_alone(&t, &lines), vec![lines[1].clone()]);
}

/// Grows `t` on one thread as `run` does (sibling pushes after new proofs included), calling `check` after every
/// piece of work, for at most `max_jobs` pieces of work taken from the tree.
fn drive(t: &mut Tree, tt: &Table, max_jobs: u64, check: &mut dyn FnMut(&Tree)) {
    let (o, att) = (t.o.clone(), t.attacker);
    let stop = AtomicBool::new(false);
    let mut d = Dfpn::new(tt, att, o.job.clone());
    let mut pending: Vec<(u32, Act, Input)> = Vec::new();
    let mut started = 0;
    loop {
        let (i, act, input) = match pending.pop() {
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
        let out = execute(&mut d, tt, &o, att, input, &stop);
        let proved = matches!(out, Outcome::Eval { r: Some(true), .. } | Outcome::Push { .. });
        let pushed: Vec<u32> = if let Outcome::Push { proven, .. } = &out { proven.clone() } else { vec![i] };
        t.apply(i, act, out, tt);
        check(t);
        if proved {
            for c in pushed {
                if let Some(inp) = t.push_targets(c) {
                    pending.push((c, Act::Push, inp));
                }
            }
        }
    }
}

/// How many passes the line from the root to node `i` has, node `i` included.
fn pass_order(t: &Tree, mut i: u32) -> u32 {
    let mut k = 0;
    while i != NONE {
        k += (t.nodes[i as usize].mv == PASS) as u32;
        i = t.nodes[i as usize].parent;
    }
    k
}

/// Pass children above `pass_expand_order` are evaluated `pass_jobs` times and never expanded, and their AND node
/// then goes to the forced reply stage; a pass child disproved within the width is never expanded, whatever its
/// order.
#[test]
fn pass_child_not_expanded_past_order() {
    // the new prices (pass_expand_order 1): a pass child of order 1 disproved within the width parks its AND node,
    // and the AND node's next work is the forced reply stage, not the pass child's expansion
    let tt = Table::with_bytes(16 << 20);
    let mut t = Tree::new(&[CENTER], false, 1, TreeOpts::new_prices()).unwrap();
    t.apply(0, Act::ExpandAnd, Outcome::Pass { prior: Prior::Wd }, &tt);
    let p = t.nodes[0].pass;
    assert!(t.nodes[p as usize].wd && pass_order(&t, p) == 1 && t.o.pass_expand_order == 1);
    assert_eq!(t.nodes[0].pn, t.o.park_price());
    let Some((i, act, Input::And { force: true, .. })) = t.take_work(&tt) else { panic!("a wd pass child was given work") };
    assert_eq!((i, act), (0, Act::Replay));
    // pass_expand_order 0: a tree grown on a quiet position (K10, Player 2 to move, Player 1 attacking: an AND
    // root whose pass position no small job proves); no pass child is ever expanded
    let o = TreeOpts { pass_expand_order: 0, job_nodes: 300, and_job_nodes: 300, ..TreeOpts::new_prices() };
    let mut t = Tree::new(&[CENTER], false, 1, o).unwrap();
    let tt = Table::with_bytes(64 << 20);
    let mut steps = 0;
    drive(&mut t, &tt, 120, &mut |t| {
        steps += 1;
        for (i, n) in t.nodes.iter().enumerate() {
            assert!(n.mv != PASS || n.state != State::Expanded, "step {steps}: pass child {i} [{}] expanded", t.line(i as u32));
        }
    });
    let passes: Vec<u32> = (0..t.nodes.len() as u32).filter(|&i| t.nodes[i as usize].mv == PASS).collect();
    println!("{} nodes after {steps} pieces of work, {} jobs; {} pass children, root {} (pn {} dn {})", t.nodes.len(), t.jobs, passes.len(), t.root_status(), t.nodes[0].pn, t.nodes[0].dn);
    assert!(!passes.is_empty());
    // the root's pass child had its two jobs, and the root went on to the reply stage
    let rp = t.nodes[0].pass;
    assert!(rp != NONE && t.nodes[0].replies_done, "the root did not reach the reply stage");
    assert_eq!((t.nodes[rp as usize].jobs, t.nodes[rp as usize].state), (t.o.pass_jobs, State::Leaf));
    // every AND node with a spent pass child reached the reply stage or is parked
    for &p in &passes {
        let (a, pn) = (t.nodes[p as usize].parent, &t.nodes[p as usize]);
        let an = &t.nodes[a as usize];
        if an.replies_done || an.decided() || pn.decided() || !(pn.wd || pn.jobs >= t.o.pass_jobs) {
            continue;
        }
        assert_eq!(an.pn, t.o.park_price(), "[{}]: a spent pass child, but its AND node is not parked", t.line(a));
    }
    check_structure(&t);
}

/// The new prices never decide a node: after every piece of work of a 200-piece run, every proven node was proven
/// by a job, the table, a replay, the tree or at once (and every real disproof is one), and the loader's checks
/// hold.
#[test]
fn pricing_never_proves() {
    let mut ps: Vec<(Position, u64)> = tactical_positions(3, 4242).into_iter().map(|p| (p, 30)).collect();
    ps.extend(positions(1, 99, false).into_iter().map(|p| (p, 300)));
    let (mut steps, mut tree_proofs) = (0, 0);
    for (p, job) in &ps {
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let o = TreeOpts { job_nodes: *job, and_job_nodes: *job, ..TreeOpts::new_prices() };
        let mut t = Tree::new(&p.moves(), false, att, o).unwrap();
        drive(&mut t, &tt, 200, &mut |t| {
            steps += 1;
            for (i, n) in t.nodes.iter().enumerate() {
                if n.pn == 0 {
                    assert!([how::JOB, how::TABLE, how::REPLAY, how::TREE, how::IMMEDIATE].contains(&n.how), "node {i} [{}] proven by {}", t.line(i as u32), how::name(n.how));
                }
                if n.dn == 0 {
                    assert_eq!(n.how, how::DISPROVED, "node {i} [{}]", t.line(i as u32));
                }
            }
            t.validate().unwrap();
        });
        tree_proofs += t.nodes.iter().filter(|n| n.pn == 0 && n.how == how::TREE).count();
        println!("{}: {} after {} jobs, {} nodes", p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "), t.root_status(), t.jobs, t.nodes.len());
        check_structure(&t);
    }
    println!("{steps} pieces of work checked, {tree_proofs} tree proofs");
    assert!(tree_proofs > 0, "no tree proof to check");
}

/// A leaf disproved within the width costs `wd_price`, and expanding it does not lower its proof number. With
/// `wd_growth` 3 its children disproved within the width cost 3 times more, so its candidates activate first,
/// at its own price; with the default `wd_growth` 1 they cost the same, and its children are expanded first.
#[test]
fn wd_expansion_does_not_lower_pn() {
    wd_expansion_with(3);
    assert_eq!(TreeOpts::new_prices().wd_growth, 1);
    wd_expansion_with(1);
}

fn wd_expansion_with(wd_growth: u32) {
    let tt = Table::with_bytes(16 << 20);
    let o = TreeOpts { wd_growth, ..TreeOpts::new_prices() };
    let mut t = Tree::new(&[CENTER], false, 1, o.clone()).unwrap();
    // the root (an AND node) has one open reply, disproved within the width: an OR leaf at wd depth 0
    t.apply(0, Act::Replay, replies(vec![(cell("L11"), Prior::Wd)], 1, 0), &tt);
    let c = t.nodes[0].children[0];
    let price = o.wd_pn;
    assert!(t.nodes[c as usize].wd);
    assert_eq!(t.nodes[c as usize].pn, price);
    // its candidates: positions the table holds as disproved within the width
    let pos = t.position(c);
    let cands: Vec<u16> = ["K11", "J11", "K12", "M12"].iter().map(|&s| cell(s)).collect();
    for &m in &cands {
        let mut q = pos.clone();
        q.make(m as usize);
        tt.put(table_key(&q, 1), Entry { pn: INF, dn: 0, best: NOMOVE, width: 10, work: 1 });
    }
    t.apply(c, Act::ExpandOr, Outcome::Cands { cands: cands.clone(), width: 24, secs: 0.0 }, &tt);
    let n = &t.nodes[c as usize];
    assert_eq!((n.state, n.children.len()), (State::Expanded, o.or_start));
    for &k in &n.children {
        assert!(t.nodes[k as usize].wd);
        assert_eq!(t.nodes[k as usize].pn, price * o.wd_growth, "a child disproved within the width below a wd expansion");
    }
    assert!(n.pn >= price, "pn {} after the expansion, {price} before", n.pn);
    let (i, act, _) = t.take_work(&tt).unwrap();
    assert_eq!((t.nodes[i as usize].parent, act), (c, Act::ExpandAnd));
    if wd_growth > 1 {
        // the last candidate is activated first (at the node's own price), then the node rises to its cheapest
        // child
        assert_eq!(t.nodes[c as usize].children.len(), cands.len(), "the last candidate was not activated first");
        assert_eq!(t.nodes[c as usize].pn, price * o.wd_growth);
    } else {
        // a tie: a child is expanded before the last candidate is activated
        assert_eq!(t.nodes[c as usize].children.len(), o.or_start, "a candidate was activated before the tied children");
        assert_eq!(t.nodes[c as usize].pn, price);
    }
    // the prices are derived from the tree's shape, so a reload gives the same numbers
    t.nodes[i as usize].busy = false;
    let t2 = Tree::from_text(&t.to_text(), o.clone()).unwrap();
    assert_eq!(t2.nodes, t.nodes);
    // the earlier pricing (wd_growth 1) on the same file: every leaf disproved within the width at wd_pn
    let t3 = Tree::from_text(&t.to_text(), TreeOpts { wd_growth: 1, ..o.clone() }).unwrap();
    assert!(t3.nodes.iter().filter(|n| n.wd).all(|n| n.pn == o.wd_pn));
}

/// An AND leaf's job gets `and_job_nodes`, an OR leaf's and a pass child's `job_nodes` (doubled for a pass
/// child's second job); a pass child that had its `pass_jobs` jobs sends its AND node to the reply stage.
#[test]
fn and_budget() {
    let tt = Table::with_bytes(16 << 20);
    let o = TreeOpts { job_nodes: 1000, and_job_nodes: 70, pass_expand_order: 0, ..TreeOpts::new_prices() };
    let budget_of = |t: &mut Tree| -> (u32, u64) {
        let Some((i, Act::Eval, Input::Eval { budget, .. })) = t.take_work(&tt) else { panic!("no evaluation") };
        t.nodes[i as usize].busy = false;
        (i, budget)
    };
    let mut t = Tree::new(&[CENTER], false, 1, o.clone()).unwrap();
    assert!(!t.nodes[0].or);
    assert_eq!(budget_of(&mut t), (0, 70), "an AND leaf");
    let mut t = Tree::new(&[CENTER], false, 2, o.clone()).unwrap();
    assert!(t.nodes[0].or);
    assert_eq!(budget_of(&mut t), (0, 1000), "an OR leaf");
    // a pass child (an OR node): job_nodes, then doubled; after its second job the AND node is parked and its
    // next work is the reply stage
    let mut t = Tree::new(&[CENTER], false, 1, o.clone()).unwrap();
    t.apply(0, Act::ExpandAnd, Outcome::Pass { prior: Prior::Unknown }, &tt);
    let p = t.nodes[0].pass;
    let open = || Outcome::Eval { r: None, pn: 40, dn: 7, universal: false, how: how::JOB, calls: 5, secs: 0.0, interrupted: false };
    assert_eq!(budget_of(&mut t), (p, 1000), "a pass child");
    assert_eq!(t.nodes[0].pn, 1 + o.pass_cost, "an AND node waiting for its pass child of order 1");
    t.apply(p, Act::Eval, open(), &tt);
    assert_eq!(t.nodes[0].pn, 40 + o.pass_cost);
    assert_eq!(budget_of(&mut t), (p, 2000), "a pass child's second job");
    t.apply(p, Act::Eval, open(), &tt);
    assert_eq!((t.nodes[p as usize].jobs, t.nodes[p as usize].state), (2, State::Leaf));
    assert_eq!(t.nodes[0].pn, o.park_price());
    let Some((0, Act::Replay, Input::And { force: true, .. })) = t.take_work(&tt) else { panic!("the spent pass child's AND node did not go to the reply stage") };
}

/// The earlier selection (`TreeOpts::default`) with other `job_nodes`, `pass_cost` and `wd_pn` (as `--job-nodes`,
/// `--tree-pass-cost` and `--wd-pn` set them) prices as the build before the selection prices did: AND leaves get
/// `job_nodes`, an AND node waiting for its replay costs `pass_cost`, and one whose pass child is dead `wd_pn`.
#[test]
fn old_prices_follow_their_knobs() {
    let tt = Table::with_bytes(16 << 20);
    let o = TreeOpts { job_nodes: 1000, pass_cost: 77, wd_pn: 5000, ..TreeOpts::default() };
    assert_eq!((o.and_budget(), o.replay_price(), o.park_price()), (1000, 77, 5000));
    let mut t = Tree::new(&[CENTER], false, 1, o.clone()).unwrap();
    assert!(!t.nodes[0].or);
    let Some((0, Act::Eval, Input::Eval { budget, .. })) = t.take_work(&tt) else { panic!("no evaluation") };
    assert_eq!(budget, 1000, "an AND leaf's first job");
    t.nodes[0].busy = false;
    t.apply(0, Act::ExpandAnd, Outcome::Pass { prior: Prior::Unknown }, &tt);
    let p = t.nodes[0].pass;
    assert_eq!(t.nodes[0].pn, 1 + 77);
    // the pass child unprovable in this tree (proof number INF, not disproved): wd_pn
    t.nodes[p as usize].pn = INF;
    t.nodes[p as usize].state = State::Leaf;
    t.recompute_all();
    assert_eq!(t.nodes[0].pn, 5000);
    // the pass child proven: pass_cost until the replay
    let proven = Outcome::Eval { r: Some(true), pn: 0, dn: INF, universal: false, how: how::JOB, calls: 5, secs: 0.0, interrupted: false };
    t.apply(p, Act::Eval, proven, &tt);
    assert_eq!(t.nodes[0].pn, 77);
    // the new prices keep their own values
    let n = TreeOpts { job_nodes: 1000, pass_cost: 77, wd_pn: 5000, ..TreeOpts::new_prices() };
    assert_eq!((n.and_budget(), n.replay_price(), n.park_price()), (20_000, 100, 100_000));
}

/// The floor on fresh replies is part of the tree's numbers: `to_text` then `from_text` gives the same tree, and a
/// file of an earlier build (fresh replies at proof number 1) gets the floor on loading.
#[test]
fn reply_floor_round_trip() {
    let tt = Table::with_bytes(16 << 20);
    let mut t = Tree::new(&[CENTER], false, 1, TreeOpts::new_prices()).unwrap();
    let f = t.o.reply_pn;
    assert!(f > 1 && TreeOpts::default().reply_pn == 1);
    t.apply(0, Act::Replay, replies(vec![(cell("K11"), Prior::Unknown), (cell("L11"), Prior::Open(5, 9)), (cell("K12"), Prior::Open(500, 9)), (cell("L12"), Prior::Proven(how::TABLE))], 4, 0), &tt);
    let pns: Vec<u32> = t.nodes[0].children.iter().map(|&c| t.nodes[c as usize].pn).collect();
    assert_eq!(pns, vec![f, f, 500, 0]);
    assert_eq!(t.nodes[0].pn, f + f + 500);
    let text = t.to_text();
    let t2 = Tree::from_text(&text, t.o.clone()).unwrap();
    assert_eq!(t2.nodes, t.nodes);
    assert_eq!(t2.to_text(), text);
    // an earlier build's file: the K11 reply (node 1) at proof number 1
    let line = text.lines().find(|l| l.starts_with("node 0 ")).unwrap();
    let mut fields: Vec<&str> = line.split(' ').collect();
    assert_eq!(fields[5], f.to_string());
    fields[5] = "1";
    let old = text.replacen(line, &fields.join(" "), 1);
    assert_ne!(old, text);
    let t3 = Tree::from_text(&old, t.o.clone()).unwrap();
    assert_eq!(t3.nodes, t.nodes);
    // with the floor off (reply_pn 1), that reply keeps what it had
    let t4 = Tree::from_text(&old, TreeOpts { reply_pn: 1, ..t.o.clone() }).unwrap();
    assert_eq!(t4.nodes[1].pn, 1);
}
