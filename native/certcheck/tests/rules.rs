//! The rules, from the rules text (docs/lab/cert-format.md section 1), as a hand-written table: every expected
//! value below is read off the text, not computed by either implementation.
use certcheck::rules::*;

fn c(s: &str) -> u16 {
    parse_cell(s).unwrap()
}

/// A position from stone lists ("K10 L10"), the side to move and the capture counts.
fn pos(p1: &str, p2: &str, to_move: u8, cap1: u8, cap2: u8) -> Pos {
    let mut p = empty_pos();
    for s in p1.split_whitespace() {
        p.cells[c(s) as usize] = 1;
    }
    for s in p2.split_whitespace() {
        p.cells[c(s) as usize] = 2;
    }
    p.to_move = to_move;
    p.cap1 = cap1;
    p.cap2 = cap2;
    p
}

fn stones(p: &Pos, v: u8) -> Vec<String> {
    (0..NCELLS as u16).filter(|&i| p.cells[i as usize] == v).map(cell_name).collect()
}

#[test]
fn cell_numbering() {
    assert_eq!(c("A19"), 0);
    assert_eq!(c("T19"), 18);
    assert_eq!(c("A18"), 19);
    assert_eq!(c("K10"), 180);
    assert_eq!(CENTER, 180);
    assert_eq!(c("T1"), 360);
    assert_eq!(c("K12"), 142);
    assert_eq!(cell_name(180), "K10");
    // the names the ACCEPTED line prints (trusted output): corners, the centre, and the round trip of every cell
    for (i, n) in [(0u16, "A19"), (18, "T19"), (19, "A18"), (142, "K12"), (180, "K10"), (342, "A1"), (360, "T1"), (8, "J19"), (7, "H19")] {
        assert_eq!(cell_name(i), n);
    }
    for i in 0..NCELLS as u16 {
        assert_eq!(parse_cell(&cell_name(i)), Some(i), "round trip of cell {i}");
    }
    assert!(parse_cell("I5").is_none(), "there is no column I");
    assert!(parse_cell("A20").is_none() && parse_cell("A0").is_none());
}

#[test]
fn first_move_only_at_the_centre() {
    let e = empty_pos();
    for i in 0..NCELLS as u16 {
        assert_eq!(legal(&e, i), i == CENTER, "{}", cell_name(i));
    }
    let p = play(&e, CENTER);
    assert_eq!(p.to_move, 2);
    // after the first stone every empty cell is legal (free opening), the occupied one is not
    assert!(legal(&p, c("L11")) && legal(&p, c("A1")) && legal(&p, c("K11")));
    assert!(!legal(&p, CENTER));
    assert!(!legal(&p, 361));
}

#[test]
fn capture_of_exactly_two() {
    // X O O X: Player 1 at K10, Player 2 at L10 M10, Player 1 plays N10
    let p = pos("K10", "L10 M10", 1, 0, 0);
    assert_eq!(count_caps(&p, c("N10"), 1), 1);
    let q = play(&p, c("N10"));
    assert_eq!(stones(&q, 2), Vec::<String>::new());
    assert_eq!(stones(&q, 1), vec!["K10", "N10"]);
    assert_eq!(q.cap1, 1);
    assert_eq!(q.to_move, 2);
    // one stone (X O X) and three stones (X O O O X) are not captured
    let p = pos("K10", "L10", 1, 0, 0);
    assert_eq!(count_caps(&p, c("M10"), 1), 0);
    assert_eq!(play(&p, c("M10")).cells[c("L10") as usize], 2);
    let p = pos("K10", "L10 M10 N10", 1, 0, 0);
    assert_eq!(count_caps(&p, c("O10"), 1), 0);
    // the pair must be the opponent's and the far end the mover's
    let p = pos("K10 L10 M10", "", 1, 0, 0);
    assert_eq!(count_caps(&p, c("N10"), 1), 0);
    let p = pos("", "K10 L10 M10", 1, 0, 0);
    assert_eq!(count_caps(&p, c("N10"), 1), 0);
}

#[test]
fn captures_in_every_direction_and_several_at_once() {
    // Player 1 at K10 captures towards each of its 8 neighbours' pairs
    let dirs = [("L10 M10", "N10"), ("J10 H10", "G10"), ("K11 K12", "K13"), ("K9 K8", "K7"), ("L9 M8", "N7"), ("J11 H12", "G13"), ("L11 M12", "N13"), ("J9 H8", "G7")];
    for (pair, flank) in dirs {
        let p = pos(flank, pair, 1, 0, 0);
        assert_eq!(count_caps(&p, c("K10"), 1), 1, "pair {pair}");
        let q = play(&p, c("K10"));
        assert_eq!(q.cap1, 1, "pair {pair}");
        assert!(stones(&q, 2).is_empty(), "pair {pair}");
    }
    // two pairs at once (east and north): +2
    let p = pos("N10 K13", "L10 M10 K11 K12", 1, 1, 0);
    let q = play(&p, c("K10"));
    assert_eq!(q.cap1, 3);
    assert!(stones(&q, 2).is_empty());
    // Player 2 captures too (only when it moves)
    let p = pos("L10 M10", "K10", 2, 0, 0);
    let q = play(&p, c("N10"));
    assert_eq!(q.cap2, 1);
    assert!(stones(&q, 1).is_empty());
}

#[test]
fn no_capture_across_the_edge() {
    // a pair on the edge row cannot be enclosed: the flank cell is off the board
    let p = pos("R19", "S19 T19", 1, 0, 0);
    for i in 0..NCELLS as u16 {
        if p.cells[i as usize] == EMPTY {
            assert_eq!(count_caps(&p, i, 1), 0, "{}", cell_name(i));
        }
    }
    // a pair at the end of a row is not captured from the start of the next row
    let p = pos("A18", "S19 T19", 1, 0, 0);
    assert_eq!(count_caps(&p, c("R19"), 1), 0);
    // a vertical pair at the top of a column: its upper flank is off the board
    let p = pos("", "T19 T18", 1, 0, 0);
    assert_eq!(count_caps(&p, c("T17"), 1), 0);
    // but a pair enclosed along the edge, with the mover's stone on the edge cell, is captured
    let p = pos("T16", "T18 T17", 1, 0, 0);
    assert_eq!(count_caps(&p, c("T19"), 1), 1);
}

#[test]
fn moving_into_a_flanked_gap_is_safe() {
    // Player 2 at M10 and P10, Player 1 at O10: Player 1's N10 makes M10 N10 O10 P10 = X O O X with the enemy
    // outside; only the mover captures, so nothing is removed
    let p = pos("O10 K10", "M10 P10", 1, 0, 0);
    let q = play(&p, c("N10"));
    assert_eq!(q.cells[c("N10") as usize], 1);
    assert_eq!(q.cells[c("O10") as usize], 1);
    assert_eq!(q.cap2, 0);
    assert_eq!(q.cap1, 0);
}

#[test]
fn five_or_more_in_a_row_wins() {
    // four in a row: not a win; the fifth stone: a win, on each axis
    let lines = [("K10 L10 M10 N10", "O10"), ("K10 K11 K12 K13", "K14"), ("K10 L9 M8 N7", "O6"), ("K10 L11 M12 N13", "O14")];
    for (four, fifth) in lines {
        let p = pos(four, "", 1, 0, 0);
        assert!(wins_at(&p, 1, c(fifth)), "{four} + {fifth}");
        assert!(!wins_at(&p, 2, c(fifth)), "Player 2 does not win with Player 1's line");
    }
    // the gap of X X _ X X
    let p = pos("K10 L10 N10 O10", "", 1, 0, 0);
    assert!(wins_at(&p, 1, c("M10")));
    // overline (six) wins
    let p = pos("K10 L10 M10 O10 P10", "", 1, 0, 0);
    assert!(wins_at(&p, 1, c("N10")));
    // three plus one with a gap left is not five
    let p = pos("K10 L10 M10", "", 1, 0, 0);
    assert!(!wins_at(&p, 1, c("O10")));
    // a line broken by an enemy stone is not five
    let p = pos("K10 L10 M10 O10", "N10", 1, 0, 0);
    assert!(!wins_at(&p, 1, c("P10")));
    // a five along the edge, and one ending in a corner
    let p = pos("A1 B1 C1 D1", "", 1, 0, 0);
    assert!(wins_at(&p, 1, c("E1")));
    let p = pos("P1 Q1 R1 S1", "", 1, 0, 0);
    assert!(wins_at(&p, 1, c("T1")));
    // no five across the row boundary (T5 and A4 are not neighbours)
    let p = pos("R5 S5 T5 A4", "", 1, 0, 0);
    assert!(!wins_at(&p, 1, c("B4")));
}

#[test]
fn five_pairs_win() {
    // the 5th pair wins
    let p = pos("K10", "L10 M10", 1, 4, 0);
    assert!(wins_at(&p, 1, c("N10")));
    // four pairs and a quiet move: no
    assert!(!wins_at(&p, 1, c("A1")));
    // from three to five with one move (two pairs at once)
    let p = pos("N10 K13", "L10 M10 K11 K12", 1, 3, 0);
    assert!(wins_at(&p, 1, c("K10")));
    let p = pos("N10 K13", "L10 M10 K11 K12", 1, 2, 0);
    assert!(!wins_at(&p, 1, c("K10")));
    // Player 2's 5th pair
    let p = pos("L10 M10", "K10", 2, 0, 4);
    assert!(wins_at(&p, 2, c("N10")));
}

#[test]
fn a_five_completed_while_capturing_wins() {
    // Player 1's N10 captures N11 N12 (enclosed with N13) and completes J10..N10
    let p = pos("J10 K10 L10 M10 N13", "N11 N12", 1, 0, 0);
    assert!(wins_at(&p, 1, c("N10")));
    let q = play(&p, c("N10"));
    assert_eq!(q.cap1, 1);
}

#[test]
fn play_root_refuses_illegal_and_winning_moves() {
    assert_eq!(play_root(&[c("K11")]), Err(RootError::Illegal(0)));
    assert_eq!(play_root(&[CENTER, CENTER]), Err(RootError::Illegal(1)));
    let five = [c("K10"), c("A1"), c("K11"), c("A3"), c("K12"), c("A5"), c("K13"), c("A7"), c("K14")];
    assert_eq!(play_root(&five), Err(RootError::Wins(8)));
    assert!(play_root(&five[..8]).is_ok());
    assert_eq!(play_root(&[]), Ok(empty_pos()));
}

#[test]
fn measure_drops_by_one_per_move() {
    let mut p = empty_pos();
    let moves = ["K10", "L10", "J10", "M10", "N10"];
    let mut m0 = measure(&p);
    for s in moves {
        p = play(&p, c(s));
        let m1 = measure(&p);
        assert_eq!(m1, m0 - 1, "after {s}");
        m0 = m1;
    }
    assert_eq!(p.cap1, 1, "N10 took L10 M10");
}
