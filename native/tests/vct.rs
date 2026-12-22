//! The threat-space solver against full-width defence: whenever VCT claims a win that VCF does not, every legal
//! defender reply to its first move is tried, and the attacker must still win from each by VCT or VCF.
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::*;

#[test]
fn vct_wins_survive_every_reply() {
    let mut rng = Rng(2024);
    let (mut claims, mut checked) = (0, 0);
    for g in 0..400 {
        let mut p = Position::new(true);
        // random but local games, to reach tactical positions
        while p.winner == 0 && p.move_count < 18 + (g % 14) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || (p.move_count == 2)).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 {
            continue;
        }
        let mut v = Vcf::new(20_000);
        if v.solve(&mut p, 8).is_some() {
            continue;
        }
        let mut t = Vct::new(60_000);
        let Some(line) = t.solve(&mut p, 3) else { continue };
        claims += 1;
        p.make(line[0]);
        if p.winner != 0 {
            continue;
        }
        for r in p.legal_moves() {
            p.make(r);
            let ok = p.winner == 0 && {
                let mut v = Vcf::new(200_000);
                let mut t = Vct::new(400_000);
                v.solve(&mut p, 10).is_some() || t.solve(&mut p, 3).is_some()
            };
            p.undo();
            assert!(ok, "game {g}: after {} the reply {} refutes the VCT line {:?}", cell_name(line[0]), cell_name(r), line.iter().map(|&c| cell_name(c)).collect::<Vec<_>>());
            checked += 1;
        }
    }
    println!("{claims} VCT wins checked against {checked} defender replies");
    assert!(claims > 0);
}
