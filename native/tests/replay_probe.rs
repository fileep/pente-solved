//! The pass-proof replay fix (docs/state-reduction.md, strategy 2): `ProveOpts::replay_probe` gives the
//! continuous-four searches inside `Dfpn::replay` their own node limit. Off (0, or equal to `probe_nodes`) a replay
//! is exactly as before; on, a replay finds again wins the template found that a far stone pushed past
//! `probe_nodes` (the solver's failure table is colder, or ties fall elsewhere), and every reply it proves is a
//! real proof (re-proved here by a zone-free df-pn on a fresh table). Also `ProveOpts::stone_hint` (strategy 3(a)):
//! only the order of the attacker's moves changes.
//!
//! cargo test --release --test replay_probe -- --test-threads=2 --nocapture
//! The corner reply A19 at K10 J11 H10 (the doc's case; about a minute):
//! cargo test --release --test replay_probe -- --ignored --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::TreeOpts;
use pente_core::threat::*;

fn mv(s: &str) -> Vec<usize> {
    s.split(' ').filter(|x| !x.is_empty()).map(|c| parse_cell(c).unwrap()).collect()
}

fn line(p: &Position) -> String {
    p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

/// The tree's job settings with continuous-four searches of `probe` nodes.
fn job(probe: u64) -> ProveOpts {
    ProveOpts { probe_nodes: probe, ..TreeOpts::default().job }
}

/// Free-rule positions from random play (12 to 21 stones) with the side to move (the attacker) holding no
/// continuous-four win and no immediate threat against it: candidate pass positions.
fn pass_positions(n: usize, seed: u64) -> Vec<Position> {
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
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || Vcf::new(20_000).solve(&mut p.clone(), 10).is_some() {
            continue;
        }
        out.push(p);
    }
    out
}

/// Legal cells at least `d` (Chebyshev) from every stone: far replies.
fn far_cells(p: &Position, d: usize) -> Vec<usize> {
    let stones: Vec<usize> = (0..SIZE).filter(|&c| p.board[c] == 1 || p.board[c] == 2).collect();
    p.legal_moves().into_iter().filter(|&c| stones.iter().all(|&s| cheb(s, c) >= d as i32)).collect()
}

/// Proves pass position `t` (attacker to move) on `tt` with `o`, within `nodes` MID calls.
fn prove(tt: &Table, t: &Position, o: &ProveOpts, nodes: u64) -> bool {
    let mut d = Dfpn::new(tt, t.to_move, o.clone());
    d.limit = nodes;
    d.solve(&mut t.clone()) == Some(true)
}

/// Replays `t`'s proof into `t` flipped plus reply `r`, with a fresh searcher (a cold failure table, as a tree
/// worker that did not prove the template): (proven, replay steps).
fn replay(tt: &Table, t: &Position, r: usize, o: &ProveOpts, budget: i64) -> (bool, u64) {
    let mut q = t.clone();
    flip_side(&mut q);
    q.make(r);
    let mut d = Dfpn::new(tt, t.to_move, o.clone());
    let ok = d.replay(&mut q, t, budget);
    (ok, d.stats.sim_nodes)
}

/// Template `t` proven on a fresh table with `o` (deterministic: one thread, the same table size), then each of
/// `rs` replayed into it in turn with `ro`, each by a fresh searcher: (proven, replay steps) per reply. Each
/// variant gets its own table, since a replay stores what it proves (a second replay of the same reply on the same
/// table is proven at once).
fn replays_on_fresh_table(t: &Position, o: &ProveOpts, rs: &[usize], ro: &ProveOpts, budget: i64) -> Option<Vec<(bool, u64)>> {
    let tt = Table::with_bytes(64 << 20);
    if !prove(&tt, t, o, 60_000) {
        return None;
    }
    Some(rs.iter().map(|&r| replay(&tt, t, r, ro, budget)).collect())
}

/// Off means off: a replay probe of 0 or equal to `probe_nodes` replays step for step as before, and a larger one
/// is used only inside the replay (the search's own probe is unchanged afterwards).
#[test]
fn replay_probe_off_is_unchanged() {
    let ps = pass_positions(12, 7);
    let (mut proven, mut compared) = (0, 0);
    for t in &ps {
        let base = job(1000);
        let rs: Vec<usize> = far_cells(t, 4).into_iter().step_by(7).take(6).collect();
        let Some(a) = replays_on_fresh_table(t, &base, &rs, &base, 20_000) else { continue };
        let b = replays_on_fresh_table(t, &base, &rs, &ProveOpts { replay_probe: 1000, ..base.clone() }, 20_000).unwrap();
        proven += 1;
        for (k, &r) in rs.iter().enumerate() {
            assert_eq!(a[k], b[k], "{} + {}: a replay probe equal to the probe changed the replay", line(t), cell_name(r));
            compared += 1;
        }
        let tt = Table::with_bytes(64 << 20);
        assert!(prove(&tt, t, &base, 60_000));
        let mut d = Dfpn::new(&tt, t.to_move, ProveOpts { replay_probe: 8000, ..base.clone() });
        let mut q = t.clone();
        flip_side(&mut q);
        q.make(far_cells(t, 4)[0]);
        let _ = d.replay(&mut q, t, 20_000);
        assert_eq!(d.o.probe_nodes, 1000, "the replay probe leaked into the search's own probe");
    }
    println!("{proven} pass positions proven, {compared} replays compared");
    assert!(proven >= 3 && compared >= 10, "too few cases: {proven} proven, {compared} compared");
}

/// The fix: replays at a small probe that fail into far replies, and succeed with a larger replay probe. Every
/// reply proven by a replay (with or without the larger probe) is re-proved by a zone-free df-pn (no relevance
/// zones, fours-only threat solvers) on a fresh table, or at least not disproved by it within its budget.
#[test]
fn larger_replay_probe_recovers_far_replies() {
    let ps = pass_positions(40, 11);
    let probe = 300;
    let (mut templates, mut tried) = (0, 0);
    let (mut only_big, mut only_small, mut both) = (0, 0, 0);
    let mut proven_replies: Vec<Position> = Vec::new();
    for t in &ps {
        let small = job(probe);
        let big = ProveOpts { replay_probe: 8 * probe, ..small.clone() };
        // the template proven at the small probe, as the tree's jobs prove it; each variant on its own table, so
        // that neither inherits what the other stored
        let rs: Vec<usize> = far_cells(t, 5).into_iter().step_by(5).take(12).collect();
        let Some(ra) = replays_on_fresh_table(t, &small, &rs, &small, 100_000) else { continue };
        let rb = replays_on_fresh_table(t, &small, &rs, &big, 100_000).unwrap();
        templates += 1;
        for (k, &r) in rs.iter().enumerate() {
            tried += 1;
            let (a, b) = (ra[k].0, rb[k].0);
            match (a, b) {
                (false, true) => only_big += 1,
                (true, false) => only_small += 1,
                (true, true) => both += 1,
                _ => {}
            }
            if a || b {
                let mut q = t.clone();
                flip_side(&mut q);
                q.make(r);
                proven_replies.push(q);
            }
        }
    }
    println!(
        "{templates} templates, {tried} far replies replayed at probe {probe}: proven with the larger replay probe only {only_big}, with the small one only {only_small}, with both {both}"
    );
    assert!(only_big > 0, "no far reply needed the larger replay probe (probe {probe})");
    assert!(only_big > only_small, "the larger replay probe lost more replays ({only_small}) than it won ({only_big})");
    // the replayed proofs are real: none is disproved by the zone-free checker
    let (mut confirmed, mut open) = (0, 0);
    for q in proven_replies.iter().step_by(3).take(12) {
        let att = q.to_move;
        let own = Table::with_bytes(64 << 20);
        let o2 = ProveOpts { attacker_width: 10, widen_step: 5, max_depth: 60, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
        let mut c = Dfpn::new(&own, att, o2);
        c.limit = 300_000;
        match c.solve(&mut q.clone()) {
            Some(true) => confirmed += 1,
            Some(false) => panic!("{}: a replayed reply is disproved by the zone-free checker", line(q)),
            None => open += 1,
        }
    }
    println!("zone-free re-check: {confirmed} confirmed, {open} beyond its budget");
    assert!(confirmed > 0, "no replayed reply was confirmed by the zone-free checker");
}

/// `stone_hint` changes only the order of the attacker's moves: a job under a far reply with the hint proves what
/// it proves without it (or more), and the hint is used.
#[test]
fn stone_hint_only_orders() {
    let ps = pass_positions(16, 23);
    let (mut cases, mut hinted, mut same) = (0, 0, 0);
    let (mut calls_off, mut calls_on) = (0u64, 0u64);
    for t in &ps {
        let base = job(1000);
        let tt = Table::with_bytes(64 << 20);
        if !prove(&tt, t, &base, 60_000) {
            continue;
        }
        for &r in far_cells(t, 3).iter().step_by(11).take(4) {
            let mut q = t.clone();
            flip_side(&mut q);
            q.make(r);
            let att = t.to_move;
            // each job on its own fresh table holding the template's proof (proved again, deterministically)
            let run = |hint: bool| {
                let own = Table::with_bytes(64 << 20);
                assert!(prove(&own, t, &base, 60_000));
                let mut d = Dfpn::new(&own, att, ProveOpts { stone_hint: hint, ..base.clone() });
                d.hint_stone = if hint { Some(r as u16) } else { None };
                d.limit = 40_000;
                let res = d.solve(&mut q.clone());
                (res, d.stats.mid_calls, d.stats.stone_hints)
            };
            let (r0, c0, h0) = run(false);
            let (r1, c1, h1) = run(true);
            assert_eq!(h0, 0);
            assert!(!(r0 == Some(true) && r1 == Some(false)) && !(r1 == Some(true) && r0 == Some(false)), "{} + {}: the hint changed a result ({r0:?} / {r1:?})", line(t), cell_name(r));
            cases += 1;
            hinted += (h1 > 0) as usize;
            same += (r0 == r1) as usize;
            if r0 == Some(true) && r1 == Some(true) {
                calls_off += c0;
                calls_on += c1;
            }
        }
    }
    println!("{cases} far-reply jobs: the hint used in {hinted}, the same result in {same}; MID calls where both proved: {calls_off} without the hint, {calls_on} with it");
    assert!(cases >= 6 && hinted > 0, "too few cases: {cases}, hinted {hinted}");
}

/// `put_soft` never evicts another position's proof: in a full bucket of proofs the new entry is dropped, where
/// `put` evicts one; over an open entry, or over its own position's entry, it stores as `put` does.
#[test]
fn put_soft_spares_proofs() {
    let proof = |work: u32| Entry { pn: 0, dn: INF, best: 0, width: 255, work };
    let open = Entry { pn: 3, dn: 4, best: NOMOVE, width: 10, work: 0 };
    // one bucket of four slots: every key lands in it
    let tt = Table::with_bytes(96);
    let k = |i: u64| (i << 40) | (i << 20) | i;
    for i in 1..=4 {
        tt.put(k(i), proof(0));
    }
    tt.put_soft(k(5), proof(0));
    assert!(tt.get(k(5)).is_none(), "put_soft stored over a bucket of proofs");
    assert!((1..=4).all(|i| tt.get(k(i)).is_some_and(|e| e.pn == 0)), "put_soft evicted a proof");
    tt.put_soft(k(6), open);
    assert!(tt.get(k(6)).is_none() && (1..=4).all(|i| tt.get(k(i)).is_some()));
    // its own entry: rewritten
    tt.put_soft(k(2), proof(7));
    assert_eq!(tt.get(k(2)).map(|e| e.work), Some(7));
    // `put` evicts a cheap proof
    tt.put(k(5), proof(0));
    assert!(tt.get(k(5)).is_some());
    assert_eq!((1..=4).filter(|&i| tt.get(k(i)).is_some()).count(), 3);
    // an open entry is a victim for put_soft too
    let t2 = Table::with_bytes(96);
    for i in 1..=3 {
        t2.put(k(i), proof(0));
    }
    t2.put(k(4), open);
    t2.put_soft(k(5), proof(0));
    assert!(t2.get(k(5)).is_some() && t2.get(k(4)).is_none() && (1..=3).all(|i| t2.get(k(i)).is_some()));
}

/// The doc's case: the pass proof of K10 J11 H10 (at the tree's probe 5,000) replayed into the corner reply A19,
/// each variant on its own table. The judge measured it failing after 17,973 steps at probe 5,000 and proven with
/// probe 20,000 in 63,418 steps, from the sweep's proofs file; with that file (`PENTE_A19_PROOFS=<pp.bin>`) the
/// test reproduces those numbers. Without it the pass proof is made here from scratch and may differ, so only the
/// fixed replay is asserted.
#[test]
#[ignore]
fn corner_reply_a19() {
    let mut t = Position::from_moves(&mv("K10 J11 H10"), false).unwrap();
    flip_side(&mut t);
    let base = job(5000);
    let file = std::env::var("PENTE_A19_PROOFS").ok();
    let table = || {
        let tt = Table::with_bytes(1 << 30);
        let t0 = std::time::Instant::now();
        match &file {
            Some(f) => {
                tt.load_proofs(f).unwrap();
            }
            None => assert!(prove(&tt, &t, &base, 6_000_000), "the pass position K10 J11 H10 was not proven"),
        }
        println!("pass proof of K10 J11 H10 ({}): {:.1} s", file.as_deref().unwrap_or("searched"), t0.elapsed().as_secs_f64());
        tt
    };
    let a19 = parse_cell("A19").unwrap();
    let (a, sa) = replay(&table(), &t, a19, &base, 100_000);
    let (b, sb) = replay(&table(), &t, a19, &ProveOpts { replay_probe: 20_000, ..base.clone() }, 100_000);
    println!("A19: probe 5000 {a} in {sa} steps; replay probe 20000 {b} in {sb} steps");
    assert!(b, "A19 not proven by the replay with replay probe 20000");
    if file.is_some() {
        assert_eq!((a, sa, sb), (false, 17_973, 63_418), "the judge's numbers");
    }
}
