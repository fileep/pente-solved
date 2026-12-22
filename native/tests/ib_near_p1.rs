//! `--near-p1 D` (A1c, src/ib.rs `NearP1`): Player 1's moves near the stones at attacker nodes, the whole list while
//! Player 2 threatens. One process-wide option set for this test binary (`ib::set_for_test`).
use pente_core::board::*;
use pente_core::ib;

fn setup() {
    let _ = ib::set_for_test(ib::IbOpts { near_p1: 2, ..Default::default() });
    assert_eq!(ib::get().near_p1, 2);
    assert!(ib::get().active());
}

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|x| parse_cell(x).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

fn cell(c: &str) -> usize {
    parse_cell(c).unwrap()
}

#[test]
fn quiet_node_keeps_near_moves_only() {
    setup();
    let p = pos("K10 J11 H10 J9");
    assert_eq!(p.to_move, 1);
    let f = ib::NearP1::at(&p).expect("quiet attacker node: filter on");
    // G10 is 1 from H10, F10 2; E10 is 3 from H10 (the nearest stone), A1 far away
    assert!(f.ok(&p, cell("G10")) && f.ok(&p, cell("F10")) && f.ok(&p, cell("L12")));
    assert!(!f.ok(&p, cell("E10")) && !f.ok(&p, cell("A1")) && !f.ok(&p, cell("K15")));
    let mut v: Vec<u16> = ["G10", "E10", "A1", "L11"].iter().map(|c| cell(c) as u16).collect();
    f.retain(&p, &mut v);
    assert_eq!(v, vec![cell("G10") as u16, cell("L11") as u16]);
}

#[test]
fn player2_four_leaves_the_list_whole() {
    setup();
    // Player 2: C3 C4 C5 C6 (a four, C2 and C7 open); Player 1 to move
    let p = pos("K10 C3 S19 C4 S17 C5 S15 C6");
    assert_eq!(p.to_move, 1);
    assert!(p.n4(2) > 0);
    assert!(ib::NearP1::at(&p).is_none());
}
