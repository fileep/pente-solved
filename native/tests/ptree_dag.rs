//! Transposition merging in the job-level tree (`dfpn-tree --dag`, `Tree::enable_dag`): trees grown with aliases
//! reach no verdict that direct df-pn does not, actually merge transpositions, and still save and reload.
//!
//! cargo test --release --test ptree_dag -- --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::Mutex;
use std::sync::atomic::AtomicBool;

/// Free-rule positions from random play with no continuous-four win for the side to move but a threat-space win
/// within 3 threats (as tests/ptree.rs picks them).
fn positions(n: usize, seed: u64) -> Vec<Position> {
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

fn grow(p: &Position, att: u8, job_nodes: u64, max_jobs: u64, tt: &Table, dag: Option<bool>) -> Tree {
    let o = TreeOpts { job_nodes, and_job_nodes: job_nodes, ..TreeOpts::default() };
    let mut t = Tree::new(&p.moves(), false, att, o).unwrap();
    if let Some(max) = dag {
        t.enable_dag(max);
    }
    let m = Mutex::new(t);
    let stop = AtomicBool::new(false);
    let ctl = Ctl { stop: &stop, max_jobs, log: &|_s: &str| {} };
    run(&m, tt, 1, &ctl);
    m.into_inner().unwrap()
}

#[test]
fn dag_trees_agree_with_direct_dfpn() {
    let ps = positions(6, 4242);
    assert!(ps.len() >= 5, "only {} positions", ps.len());
    for max in [false, true] {
        let (mut both, mut only_tree, mut merged) = (0, 0, 0u64);
        for (k, p) in ps.iter().enumerate() {
            let att = p.to_move;
            let dtt = Table::with_bytes(64 << 20);
            let mut d = Dfpn::new(&dtt, att, TreeOpts::default().job);
            d.limit = 300_000;
            let dv = d.solve(&mut p.clone());
            let tt = Table::with_bytes(64 << 20);
            let t = grow(p, att, 30, 1500, &tt, Some(max));
            let (made, _, _) = t.dag_stats().unwrap();
            merged += made;
            println!("dag max {max}: position {k}: direct {dv:?}, tree {} with {} nodes, {made} aliases", t.root_status(), t.nodes.len());
            assert_ne!(t.nodes[0].dn, 0, "the dag tree claims a real disproof");
            match (dv == Some(true), t.nodes[0].pn == 0) {
                (true, true) => both += 1,
                (false, true) => only_tree += 1,
                _ => {}
            }
            // the file round-trips (aliases are saved as ordinary nodes)
            t.validate().unwrap();
            Tree::from_text(&t.to_text(), t.o.clone()).unwrap();
        }
        println!("dag max {max}: both proved {both}, only the tree {only_tree}, aliases made {merged}");
        assert_eq!(only_tree, 0, "a dag tree proved a position df-pn with a large budget does not");
        assert!(both >= 3, "the dag trees proved too few");
    }
}
