//! df-pn attacker moves under "must defend": when the defender wins by continuous fours if the attacker passes,
//! the attacker's list keeps only that win's zone and the attacker's global counters. The moves the rule drops
//! must lose to a defender continuous-four win (else the rule would cost proofs for nothing).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;

fn attacker_list(p: &Position, must_defend: bool) -> Vec<u16> {
    let tt = Table::with_bytes(1 << 22);
    let o = ProveOpts { must_defend, keep_tactical: 0, ..Default::default() };
    let mut d = Dfpn::new(&tt, p.to_move, o);
    let mut q = p.clone();
    d.root_replies(&mut q)
}

/// The rule's candidate set: the defender's continuous-four zone after an attacker pass, plus the attacker's
/// global counters (same budget as the default options' probe).
fn allowed(p: &Position) -> Option<Vec<u16>> {
    let mut q = p.clone();
    flip_side(&mut q);
    let mut v = Vcf::with_bits(ProveOpts::default().probe_nodes, 20);
    v.solve_zone(&mut q, 10)?;
    let mut z = v.zone().clone();
    global_counters(p, p.to_move, &mut z);
    Some(z)
}

#[test]
fn must_defend_drops_only_losing_moves() {
    // Player 2 has an open three on row 5; Player 1 (to move) must stop it
    let mv: Vec<usize> = "K10 F5 K12 G5 L11 H5".split(' ').map(|x| parse_cell(x).unwrap()).collect();
    let p = Position::from_moves(&mv, false).unwrap();
    let md = attacker_list(&p, true);
    let names = |v: &[u16]| v.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>();
    assert!(md.iter().any(|&c| ["E5", "J5", "D5", "K5"].iter().any(|s| parse_cell(s) == Some(c as usize))), "no block among {:?}", names(&md));
    let z = allowed(&p).expect("Player 2 wins after a pass");
    assert!(md.iter().all(|c| z.contains(c)), "{:?} outside the zone", names(&md));
    // random middle-game positions: every plain-list move outside the rule's set loses at once
    let mut rng = Rng(77);
    let (mut fired, mut dropped) = (0, 0);
    for g in 0..400 {
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 10 + (g % 14) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        let me = p.to_move;
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || Vcf::new(20_000).with_capture_threats(false).solve(&mut p.clone(), 10).is_some() {
            continue;
        }
        let Some(z) = allowed(&p) else { continue };
        fired += 1;
        let md = attacker_list(&p, true);
        assert!(md.iter().all(|c| z.contains(c)), "game {g}: {:?} outside the zone", names(&md));
        for &c in attacker_list(&p, false).iter().filter(|c| !z.contains(c)) {
            let mut q = p.clone();
            q.make(c as usize);
            dropped += 1;
            let lost = q.winner == 3 - me || q.winning_move(3 - me).is_some() || Vcf::new(200_000).solve(&mut q, 12).is_some();
            assert!(lost, "game {g}: dropped {} does not lose ({:?})", cell_name(c as usize), names(&p.moves().iter().map(|&m| m as u16).collect::<Vec<_>>()));
        }
    }
    println!("must defend fired in {fired} positions; {dropped} dropped moves, each lost to a defender continuous-four win");
    assert!(fired > 0 && dropped > 0);
}
