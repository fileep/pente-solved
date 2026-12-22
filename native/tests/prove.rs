//! The prover on positions where VCT finds a win that VCF does not: it should prove most of them, and in strict
//! mode (VCF zones only) every proof is sound by construction.
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;
use std::collections::HashMap;
use std::sync::Mutex;

#[test]
#[ignore]
fn prover_finds_threat_wins() {
    let mut rng = Rng(2024);
    let (mut cases, mut strict, mut threat) = (0, 0, 0);
    for g in 0..400 {
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 18 + (g % 14) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 { continue; }
        let mut v = Vcf::new(20_000);
        if v.solve(&mut p, 8).is_some() { continue; }
        let mut t = Vct::new(60_000);
        if t.solve(&mut p, 3).is_none() { continue; }
        cases += 1;
        for mode in [false, true] {
            let cache: Cache = Mutex::new(HashMap::new());
            let o = ProveOpts { max_nodes: 300_000, threat_mode: mode, ..Default::default() };
            let mut pr = Prover::new(p.clone(), o, &cache);
            let r = pr.run();
            if r == Some(true) { if mode { threat += 1 } else { strict += 1 } }
            println!("case {cases} mode {mode}: {:?} {:?} proof {}", r, pr.stats, pr.proof_size());
        }
    }
    println!("{cases} VCT positions: strict proved {strict}, threat mode proved {threat}");
}
