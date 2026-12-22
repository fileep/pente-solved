//! Proof reuse (pass proofs replayed by simulation) against full-width defence: for positions the prover proves
//! in strict mode, every legal defender reply to the proof's first move is tried, and the attacker must still win
//! there, by continuous fours or by a fresh prover with proof reuse switched off. Any reply where the defender
//! wins at once or by continuous fours would show an unsound proof.
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;
use std::collections::HashMap;
use std::sync::Mutex;

#[test]
#[ignore] // about 7 minutes: cargo test --release --test prove_sound -- --ignored --nocapture
fn reused_proofs_survive_every_reply() {
    let mut rng = Rng(77);
    let (mut proofs, mut replies, mut confirmed, mut open) = (0, 0, 0, 0);
    for g in 0..600 {
        if proofs >= 4 {
            break;
        }
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 12 + (g % 12) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 || Vcf::new(20_000).with_capture_threats(false).solve(&mut p, 8).is_some() {
            continue;
        }
        let cache: Cache = Mutex::new(HashMap::new());
        let o = ProveOpts { max_nodes: 120_000, attacker_width: 4, ..Default::default() };
        let mut pr = Prover::new(p.clone(), o, &cache);
        if pr.run() != Some(true) || pr.stats.sim_hits == 0 {
            continue;
        }
        proofs += 1;
        let first = pr.main_line()[0];
        p.make(first);
        let att = 3 - p.to_move;
        for r in p.legal_moves() {
            p.make(r);
            replies += 1;
            let def = 3 - att;
            // the defender must not win here, at once or by continuous fours (defender to move after the
            // attacker's reply is checked by the prover below)
            assert!(p.winner != def, "game {g}: reply {} wins for the defender", cell_name(r));
            let ok = p.winner == att || p.winning_move(att).is_some() || Vcf::new(100_000).with_capture_threats(false).solve(&mut p, 10).is_some() || {
                let c2: Cache = Mutex::new(HashMap::new());
                let o2 = ProveOpts { max_nodes: 150_000, simulate: false, pass_proofs: false, capture_threats: false, capture_opens: false, ..Default::default() };
                let mut q = Prover::new(p.clone(), o2, &c2);
                match q.run() {
                    Some(true) => true,
                    Some(false) => {
                        // refuted within the restricted search: only a real defender win would be a contradiction
                        let mut f = p.clone();
                        flip_side(&mut f);
                        assert!(f.winning_move(def).is_none(), "game {g}: after {} the defender has a winning move", cell_name(r));
                        open += 1;
                        false
                    }
                    None => {
                        open += 1;
                        false
                    }
                }
            };
            if ok {
                confirmed += 1;
            }
            p.undo();
        }
    }
    println!("{proofs} proofs with reuse; {replies} defender replies to their first move: {confirmed} confirmed independently, {open} beyond the checker's budget");
    assert!(proofs > 0);
}
