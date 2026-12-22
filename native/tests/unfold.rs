//! The unfolding verifier (src/unfold.rs): a position the zone-free checker does not re-prove directly is checked
//! as an explicit proof tree along the prover's moves, and a hint can only make that check fail.
//!
//! cargo test --release --test unfold -- --test-threads=2 --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::ptree::*;
use pente_core::threat::*;
use pente_core::unfold::{self, Hints, Unfold};
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};

fn cells(s: &str) -> Vec<usize> {
    s.split(' ').filter(|x| !x.is_empty()).map(|x| parse_cell(x).unwrap()).collect()
}

/// The position after Player 1's stones `p1` and Player 2's `p2`, played alternately (free rule; Player 1's
/// first stone is the centre).
fn position(p1: &str, p2: &str) -> Position {
    let (a, b) = (cells(p1), cells(p2));
    let mut mv = Vec::new();
    for i in 0..a.len().max(b.len()) {
        mv.extend(a.get(i));
        mv.extend(b.get(i));
    }
    Position::from_moves(&mv, false).unwrap()
}

/// Player 1 to move, one move from a double three: M10 makes the open three K10 L10 M10 and the split three
/// M10 _ M12 M13, so every reply leaves a continuous-four win, but there is no four to play yet. Player 2's stones
/// are in a far corner.
fn fork() -> Position {
    position("K10 L10 M12 M13", "A1 A3 C1 C3")
}

/// The fork position with Player 2's open four O12 P13 Q14 R15 (five cells N11 and S16) instead of the corner
/// stones: a real win for the defender, whatever Player 1 plays.
fn fork_lost() -> Position {
    position("K10 L10 M12 M13", "O12 P13 Q14 R15")
}

/// Hints (a table) holding a proof of `q` (attacker `att`) whose best move is `m`, stored as the prover stores
/// it: in the canonical orientation.
fn hints_with(entries: &[(&Position, usize)], att: u8) -> Hints {
    let t = Table::with_bytes(1 << 20);
    for &(q, m) in entries {
        let best = tables().sym[q.canon_sym()][m];
        t.put(table_key(q, att), Entry { pn: 0, dn: INF, best, width: LOADED, work: 1 });
    }
    Hints::Table(Arc::new(t))
}

fn no_hints() -> Hints {
    Hints::Table(Arc::new(Table::with_bytes(1 << 20)))
}

/// The checker's settings with `nodes` MID calls per unfolded position and at most `max` positions.
fn opts(nodes: u64, max: usize) -> CheckOpts {
    let mut c = CheckOpts::new(10, 5, nodes);
    c.unfold_nodes = nodes;
    c.unfold_max = max;
    c
}

fn run(q: &Position, hints: &Hints, c: &CheckOpts, depth: usize, tpl: Option<usize>) -> (bool, usize, Option<String>) {
    let own = Table::with_bytes(16 << 20);
    let mut u = Unfold::new(1, c, &own, hints);
    let ok = u.check(&mut q.clone(), depth, tpl);
    (ok, u.positions, u.fail)
}

/// A position the checker cannot prove in 1 MID call (no win at once, no continuous fours) unfolds in 2 plies:
/// the hint M10, then every one of Player 2's 352 legal replies leaves a continuous-four win. Fewer plies, no hint
/// or a position cap below the tree's size fail. The hint is read in any symmetric orientation of the position,
/// and the pass template's move stands in for a missing entry.
#[test]
fn unfolds_a_double_three_in_two_plies() {
    let q = fork();
    let m = parse_cell("M10").unwrap();
    assert_eq!(q.to_move, 1);
    assert!(q.winning_move(1).is_none() && Vcf::new(100_000).with_capture_threats(false).solve(&mut q.clone(), 10).is_none());
    let c = opts(1, 300_000);
    let own = Table::with_bytes(16 << 20);
    let mut d = Dfpn::new(&own, 1, c.opts.clone());
    d.limit = 1;
    assert_ne!(d.solve(&mut q.clone()), Some(true), "the checker proves the fork in 1 call");
    let hints = hints_with(&[(&q, m)], 1);
    assert_eq!(unfold::hint(&hints, &q, 1), Some(m));
    let (ok, n, fail) = run(&q, &hints, &c, 2, None);
    println!("fork, 2 plies: {ok} after {n} positions ({fail:?})");
    assert!(ok && fail.is_none());
    assert_eq!(n, 2 + q.legal_moves().len() - 1, "one attacker node, one defender node, every legal reply");
    // the spec's entry point counts the same positions
    let mut count = 0;
    assert!(unfold::check(&q, 1, &c, &Table::with_bytes(16 << 20), &hints, 2, &mut count, None));
    assert_eq!(count, n);
    // one ply is not enough, and neither is a cap below the tree's size
    let (ok, _, fail) = run(&q, &hints, &c, 1, None);
    assert!(!ok && fail.as_deref().is_some_and(|f| f.starts_with("not re-proved with no plies left after M10")), "{fail:?}");
    let (ok, _, fail) = run(&q, &hints, &opts(1, 100), 2, None);
    assert!(!ok && fail.as_deref().is_some_and(|f| f.starts_with("position cap")), "{fail:?}");
    // no entry: fails, unless the pass template's move is given
    let empty = no_hints();
    let (ok, _, fail) = run(&q, &empty, &c, 2, None);
    assert!(!ok && fail.as_deref() == Some("no hint and no VCF line"), "{fail:?}");
    assert!(run(&q, &empty, &c, 2, Some(m)).0);
    // every symmetric copy of the position reads the same entry, mapped to its own orientation
    let t = tables();
    for s in 0..8 {
        let mv: Vec<usize> = q.moves().iter().map(|&x| t.sym[s][x] as usize).collect();
        let qs = Position::from_moves(&mv, false).unwrap();
        assert_eq!(qs.canon_key(), q.canon_key());
        assert_eq!(unfold::hint(&hints, &qs, 1), Some(t.sym[s][m] as usize), "symmetry {s}");
        assert!(run(&qs, &hints, &c, 2, None).0, "symmetry {s}");
    }
    // a transposition (the same stones in another order) reads it too
    let qt = Position::from_moves(&cells("K10 A3 M13 A1 L10 C3 M12 C1"), false).unwrap();
    assert_eq!(unfold::hint(&hints, &qt, 1), Some(m));
}

/// A corrupted hint fails the check: an illegal move (an occupied cell), a legal move that does not win, an entry
/// that is not a proof, a pass template's move on an occupied cell.
#[test]
fn corrupted_hints_fail() {
    let q = fork();
    let c = opts(1, 300_000);
    for (bad, why) in [("K10", "occupied"), ("M13", "occupied"), ("S19", "loses"), ("A19", "loses"), ("N10", "loses")] {
        let hints = hints_with(&[(&q, parse_cell(bad).unwrap())], 1);
        for depth in [2, 4] {
            let (ok, n, fail) = run(&q, &hints, &c, depth, None);
            println!("hint {bad} ({why}), {depth} plies: {ok} after {n} positions: {fail:?}");
            assert!(!ok, "hint {bad} ({why}) accepted at {depth} plies");
        }
    }
    // an open entry (not a proof) gives no hint
    let open = Table::with_bytes(1 << 20);
    open.put(table_key(&q, 1), Entry { pn: 3, dn: 5, best: tables().sym[q.canon_sym()][parse_cell("M10").unwrap()], width: 10, work: 9 });
    let open = Hints::Table(Arc::new(open));
    assert_eq!(unfold::hint(&open, &q, 1), None);
    assert!(!run(&q, &open, &c, 2, None).0);
    // a pass template's move on an occupied cell
    let empty = no_hints();
    let (ok, _, fail) = run(&q, &empty, &c, 2, Some(parse_cell("L10").unwrap()));
    assert!(!ok && fail.as_deref().is_some_and(|f| f.contains("illegal")), "{fail:?}");
    // the hints of the other attacker are not read (the table key carries the attacker's salt)
    let other = hints_with(&[(&q, parse_cell("M10").unwrap())], 2);
    assert_eq!(unfold::hint(&other, &q, 1), None);
}

/// A position the defender really wins (its open four) is rejected, whatever the hint, the depth and the budget:
/// after the hint M10 the defender plays its five (ply 2).
#[test]
fn a_real_defender_win_is_rejected() {
    let q = fork_lost();
    let m = parse_cell("M10").unwrap();
    assert!(q.winning_move(2).is_some() && q.winning_move(1).is_none());
    let hints = hints_with(&[(&q, m)], 1);
    for (nodes, depth) in [(1, 2), (1, 4), (20_000, 2), (20_000, 6)] {
        let (ok, n, fail) = run(&q, &hints, &opts(nodes, 300_000), depth, None);
        println!("open four of the defender, {nodes} calls, {depth} plies: {ok} after {n} positions: {fail:?}");
        assert!(!ok);
        assert!(fail.as_deref().is_some_and(|f| f.starts_with("the defender wins at once after M10")), "{fail:?}");
    }
    // a hint at every position on the way does not help: the defender's five is a reply like any other
    let mut after = q.clone();
    after.make(m);
    let mut tpl = after.clone();
    flip_side(&mut tpl);
    let hints = hints_with(&[(&q, m), (&tpl, parse_cell("N10").unwrap())], 1);
    assert!(!run(&q, &hints, &opts(1, 300_000), 4, None).0);
}

// ---- small proven trees, as in tests/ptree.rs

fn tactical_positions(n: usize, seed: u64) -> Vec<Position> {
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
        if Vct::new(60_000).with_options(false, VCT_THREATS).solve(&mut p.clone(), 3).is_none() {
            continue;
        }
        out.push(p);
    }
    out
}

fn grow(p: &Position, att: u8, job_nodes: u64, max_jobs: u64, tt: &Table) -> Tree {
    let o = TreeOpts { job_nodes, ..Default::default() };
    let t = Tree::new(&p.moves(), false, att, o).unwrap();
    let m = Mutex::new(t);
    let stop = AtomicBool::new(false);
    let ctl = Ctl { stop: &stop, max_jobs, log: &|_s: &str| {} };
    pente_core::ptree::run(&m, tt, 1, &ctl);
    m.into_inner().unwrap()
}

fn summary(r: &Check) -> (bool, usize, usize, usize, usize, usize, usize, Vec<String>, Vec<String>, usize) {
    (r.root_proven, r.or_nodes, r.and_nodes, r.replies, r.by_tree, r.checked, r.confirmed, r.refuted.clone(), r.unconfirmed.clone(), r.immediate)
}

/// Small proven trees (tests/ptree.rs) give the same `verify` result with the prover's table as hints as without
/// (the direct check confirms every position, so nothing is unfolded), and both pass (dfpn-tree prints VERIFIED).
/// With a checker budget too small for the direct check, the unfolding along the prover's moves confirms
/// positions the direct check leaves, and never refutes anything.
#[test]
fn hints_change_nothing_where_the_direct_check_confirms() {
    let ps = tactical_positions(8, 4242);
    let (mut trees, mut unfolded) = (0, 0);
    for p in ps.iter() {
        let att = p.to_move;
        let tt = Arc::new(Table::with_bytes(64 << 20));
        let t = grow(p, att, 30, 1500, &tt);
        if t.nodes[0].pn != 0 || t.nodes.len() > 80 || t.nodes.len() < 2 {
            continue;
        }
        let mut c = CheckOpts::new(10, 5, 200_000);
        c.threads = 1;
        let plain = t.verify(&c);
        let mut ch = c.clone();
        ch.hints = Some(Hints::Table(tt.clone()));
        (ch.unfold_depth, ch.unfold_max, ch.unfold_nodes) = (10, 300_000, 50_000);
        let with = t.verify(&ch);
        let line = p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
        println!("{line}: {} nodes; {}/{} re-proved without hints, {}/{} with", t.nodes.len(), plain.confirmed, plain.checked, with.confirmed, with.checked);
        assert!(plain.verified(), "{line}: {:?}", plain.unconfirmed);
        assert_eq!(summary(&with), summary(&plain), "{line}: hints changed the result of a check the direct test confirms");
        // a 1-call checker: the direct check confirms only wins at once and continuous fours; the unfolding goes on
        let mut tiny = c.clone();
        tiny.nodes = 1;
        let direct = t.verify(&tiny);
        let mut tu = tiny.clone();
        tu.hints = Some(Hints::Table(tt.clone()));
        (tu.unfold_depth, tu.unfold_max, tu.unfold_nodes) = (6, 20_000, 3000);
        let u = t.verify(&tu);
        // the prover's proofs saved and read back in the compact form give the same hints, so the same result
        let path = std::env::temp_dir().join(format!("pente-unfold-test-{}-{trees}.bin", std::process::id()));
        let path = path.to_str().unwrap();
        tt.save_proofs_with(path, SaveOpts { tournament: Some(false), ..Default::default() }).unwrap();
        let (sorted, read) = Hints::load(&[path], false).unwrap();
        std::fs::remove_file(path).ok();
        println!("  compact hints: {} ({:?})", read[0], sorted);
        assert!(read[0].kept > 0 && sorted.len() == Some(read[0].kept));
        let th = Hints::Table(tt.clone());
        for i in 0..t.nodes.len() {
            let pos = t.position(i as u32);
            let mut flipped = pos.clone();
            flip_side(&mut flipped);
            for q in [pos.clone(), flipped] {
                assert_eq!(unfold::hint(&sorted, &q, att), unfold::hint(&th, &q, att), "node {i}");
            }
        }
        let mut ts = tu.clone();
        ts.hints = Some(sorted);
        assert_eq!(summary(&t.verify(&ts)), summary(&u), "{line}: compact hints changed the unfolding's result");
        println!("  1-call checker: {}/{} re-proved directly, {}/{} with the unfolding", direct.confirmed, direct.checked, u.confirmed, u.checked);
        assert!(u.refuted == direct.refuted && u.checked == direct.checked);
        assert!(u.confirmed >= direct.confirmed);
        assert!(u.unconfirmed.iter().all(|l| direct.unconfirmed.contains(l)), "the unfolding lost a position the direct check confirms");
        unfolded += u.confirmed - direct.confirmed;
        trees += 1;
        if trees >= 3 {
            break;
        }
    }
    println!("{trees} proven trees, {unfolded} positions confirmed only by unfolding");
    assert!(trees >= 2, "only {trees} proven trees");
    assert!(unfolded > 0, "the unfolding confirmed nothing the 1-call checker left");
}

/// The compact form (`Hints::load`) reads format 3 files of any rule record that fits the run and format 2 files,
/// keeps one word per position (a file loaded twice), and refuses a file of the other rule, a truncated one, one
/// whose trailer does not match its records and one that is not a proofs file. The table form reads the same file.
#[test]
fn compact_hints_read_and_refuse_files() {
    let dir = std::env::temp_dir();
    let name = |s: &str| dir.join(format!("pente-unfold-{}-{s}.bin", std::process::id())).to_str().unwrap().to_string();
    let (q, m) = (fork(), parse_cell("M10").unwrap());
    let (q2, n10) = (fork_lost(), parse_cell("N10").unwrap());
    let t = Table::with_bytes(1 << 20);
    for (p, mv) in [(&q, m), (&q2, n10)] {
        t.put(table_key(p, 1), Entry { pn: 0, dn: INF, best: tables().sym[p.canon_sym()][mv], width: LOADED, work: 5 });
    }
    let free = name("free");
    t.save_proofs_with(&free, SaveOpts { tournament: Some(false), ..Default::default() }).unwrap();
    let (h, r) = Hints::load(&[&free], false).unwrap();
    println!("{}: {h:?}", r[0]);
    assert_eq!((r[0].format, r[0].records, r[0].kept, h.len()), (3, 2, 2, Some(2)));
    assert_eq!(unfold::hint(&h, &q, 1), Some(m));
    assert_eq!(unfold::hint(&h, &q2, 1), Some(n10));
    assert_eq!(unfold::hint(&h, &q, 2), None, "the other attacker's key");
    let (h2, _) = Hints::load(&[&free, &free], false).unwrap();
    assert_eq!(h2.len(), Some(2));
    assert_eq!(unfold::hint(&h2, &q, 1), Some(m));
    // the rules
    assert!(Hints::load(&[&free], true).is_err(), "a free-rule file taken under the tournament rule");
    let any = name("any");
    t.save_proofs_with(&any, SaveOpts::default()).unwrap();
    assert!(Hints::load(&[&any], true).is_ok() && Hints::load(&[&any], false).is_ok());
    // damaged files
    let b = std::fs::read(&free).unwrap();
    let cut = name("cut");
    std::fs::write(&cut, &b[..b.len() - 1]).unwrap();
    assert!(Hints::load(&[&cut], false).is_err(), "a truncated file");
    let mut bad = b.clone();
    let k = bad.len() - 16;
    bad[k] ^= 1;
    let trailer = name("trailer");
    std::fs::write(&trailer, &bad).unwrap();
    assert!(Hints::load(&[&trailer], false).is_err(), "a trailer that does not match");
    let junk = name("junk");
    std::fs::write(&junk, b"not a proofs file at all").unwrap();
    assert!(Hints::load(&[&junk], false).is_err());
    // format 2: the magic and (salted key, best move) records
    let f2 = name("f2");
    let mut b2 = b"PNPROOF\x02".to_vec();
    b2.extend(table_key(&q, 1).to_le_bytes());
    b2.extend(tables().sym[q.canon_sym()][m].to_le_bytes());
    std::fs::write(&f2, &b2).unwrap();
    let (h, r) = Hints::load(&[&f2], false).unwrap();
    assert_eq!((r[0].format, r[0].kept), (2, 1));
    assert_eq!(unfold::hint(&h, &q, 1), Some(m));
    // the table form
    let (ht, _) = Hints::load_table(&[&free], 1 << 20, false).unwrap();
    assert_eq!(unfold::hint(&ht, &q, 1), Some(m));
    assert_eq!(unfold::hint(&ht, &q2, 1), Some(n10));
    for p in [free, any, cut, trailer, junk, f2] {
        std::fs::remove_file(p).ok();
    }
}

/// A real leaf of the H10 proof, 14 plies below the task J9 L11 J10 L10 L9 E9, where the 20-ply unfolding stopped
/// with no move: the prover's files hold none (its jobs end the line at a capture-threat VCF win), and the
/// checker's fours-only continuous fours and a 1-call df-pn do not prove it. The prover's VCF (capture threats)
/// proposes the moves, and the unfolding checks every reply to each of them; with the fours-only solver as the
/// proposer, or too few plies, the check fails.
#[test]
fn the_provers_vcf_proposes_moves_where_the_files_have_none() {
    let line = "K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10 J13 H10 J9 L11 J10 L10 L9 E9 F12 L11 J10 J11 N12 H14 G11 E13 J8 H6 J7 J6 D8 K12";
    let q = Position::from_moves(&cells(line), false).unwrap();
    assert_eq!(q.to_move, 1);
    assert!(q.winning_move(1).is_none());
    assert!(Vcf::new(100_000).with_capture_threats(false).solve(&mut q.clone(), 10).is_none(), "the checker's VCF wins");
    let l = Vcf::new(100_000).solve(&mut q.clone(), 20).expect("the prover's VCF finds no line");
    println!("the prover's VCF: {}", l.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "));
    let c = opts(1, 300_000);
    let own = Table::with_bytes(16 << 20);
    let empty = no_hints();
    let mut u = Unfold::new(1, &c, &own, &empty);
    let ok = u.check(&mut q.clone(), 14, None);
    println!("unfolded with VCF moves: {ok}, {} positions, depth {}, {} VCF moves, {} checker calls ({:?})", u.positions, u.deepest, u.vcf_hints, u.calls(), u.fail);
    assert!(ok && u.vcf_hints >= 1);
    // too few plies for the line
    let (ok, _, fail) = run(&q, &empty, &c, 1, None);
    assert!(!ok, "{fail:?}");
}
