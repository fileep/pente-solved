//! The parallel `dfpn-tree` options (src/par.rs, all off by default): trees grown by 3 workers with condition-variable
//! wake-ups, log lines written outside the lock, shared reply stages (`--par-split 2`) and a shared move cache keep
//! the tree's structure, and whatever they prove direct df-pn proves too.
//!
//! The options are process-wide (`par::set_for_test`, `andx::set_for_test`), so every test here holds one lock.
//! cargo test --release --test par -- --test-threads=1 --nocapture
use pente_core::andx::{self, AndxOpts};
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::par::{self, ParOpts, SharedMoves};
use pente_core::play::Rng;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;

static SERIAL: Mutex<()> = Mutex::new(());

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

#[test]
fn shared_moves_round_trip() {
    let m = SharedMoves::new(1000);
    assert!(m.get(7).is_none());
    m.put(7, &[(3, 9), (4, 1)], true);
    let e = m.get(7).unwrap();
    assert_eq!((e.0.clone(), e.1), (vec![(3, 9), (4, 1)], true));
    assert!(m.contains(7) && !m.contains(8));
    // a full shard is cleared, not grown
    for k in 0..10_000u64 {
        m.put(k << 58 | k, &[], false);
    }
    assert!(m.clears.load(std::sync::atomic::Ordering::Relaxed) > 0);
}

/// Trees of small jobs on 3 workers with every parallel option on and the reply mini-jobs on: nothing left held,
/// every AND node's replies accounted for, a reload gives the same verdicts, no real disproof claimed, and every
/// proof is one direct df-pn finds.
#[test]
fn parallel_options_keep_trees_sound() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    andx::set_for_test(Some(AndxOpts { reply_jobs: 2000, reply_jobs_total: 200_000, reply_giveup: (16, 4), table_first: 0, reply_jobs_final: 20_000, reply_jobs_few: 8 }));
    par::set_for_test(Some(ParOpts { stats: true, wake: true, log_unlocked: true, split: 2, moves: 100_000, spec_shift: 1 }));
    let mut ps: Vec<(Position, u64, u64)> = positions(4, 4242, true).into_iter().map(|p| (p, 30, 1500)).collect();
    ps.extend(positions(3, 99, false).into_iter().map(|p| (p, 300, 800)));
    let mut proven = 0;
    for (p, job, max_jobs) in &ps {
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let t = Tree::new(&p.moves(), false, att, TreeOpts { job_nodes: *job, and_job_nodes: *job, ..TreeOpts::default() }).unwrap();
        let m = Mutex::new(t);
        let lines = Mutex::new(Vec::<String>::new());
        let stop = AtomicBool::new(false);
        let log = |s: &str| lines.lock().unwrap().push(s.to_string());
        run(&m, &tt, 3, &Ctl { stop: &stop, max_jobs: *max_jobs, log: &log });
        let t = m.into_inner().unwrap();
        for (i, n) in t.nodes.iter().enumerate() {
            assert!(!n.busy && !n.gen_busy, "node {i} left busy");
            if n.state == State::Expanded && !n.or && n.replies_done && n.how != how::DISPROVED {
                assert_eq!(n.n_cheap as usize + n.children.len(), n.n_replies as usize, "node {i}: replies not accounted for");
            }
        }
        t.validate().unwrap();
        let t2 = Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
        for (a, b) in t.nodes.iter().zip(&t2.nodes) {
            assert_eq!((a.pn == 0, a.dn == 0), (b.pn == 0, b.dn == 0));
        }
        assert_ne!(t.nodes[0].dn, 0, "a real disproof claimed");
        assert!(lines.lock().unwrap().iter().any(|l| l.starts_with("par-stats all 3 workers")));
        println!("{}: {} with {} nodes in {} jobs", p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "), t.root_status(), t.nodes.len(), t.jobs);
        if t.nodes[0].pn == 0 {
            proven += 1;
            let direct = Table::with_bytes(64 << 20);
            let mut d = Dfpn::new(&direct, att, TreeOpts::default().job);
            d.limit = 300_000;
            assert_eq!(d.solve(&mut p.clone()), Some(true), "the tree proved a position df-pn does not");
        }
    }
    par::set_for_test(None);
    andx::set_for_test(None);
    println!("{proven} of {} trees proven", ps.len());
    assert!(proven >= 4, "only {proven} trees proven");
}
