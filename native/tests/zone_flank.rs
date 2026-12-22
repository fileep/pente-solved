//! The defender's move list at a threatened node (the cells the attacker's continuous-four win after a pass
//! depended on, plus global counters) must contain every cell where a defender stone could spoil that win. One
//! such cell is the far flank of a pair the attacker forms during the win: with a defender stone there, the
//! defender's forced block captures the pair.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::prove::*;
use pente_core::threat::*;

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|x| parse_cell(x).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

#[test]
fn zone_holds_capture_flanks_of_new_pairs() {
    // Player 1: K10 G10 L10 (row G10 . . K10 L10) and H11 H12 (column); Player 2 to move. After a Player 2
    // pass, H10 makes a four (five at J10) and an open three, and the forced block at J10 is followed by an open
    // four in the column. With a Player 2 stone on F10, the block at J10 captures G10 H10 and the win is gone,
    // so F10 must be among Player 2's moves (it is: the continuous-four search records it as a capture reply
    // later in the line).
    let mut p = pos("K10 A1 G10 T1 L10 A19 H11 T19 H12");
    assert_eq!(p.to_move, 2);
    let f10 = parse_cell("F10").unwrap();
    let mut q = p.clone();
    flip_side(&mut q);
    assert!(Vcf::new(100_000).solve(&mut q, 10).is_some(), "Player 1 wins after a pass");
    let mut r = p.clone();
    r.make(f10);
    assert!(Vcf::new(100_000).solve(&mut r, 10).is_none(), "F10 spoils the win");
    let tt = Table::with_bytes(1 << 22);
    let mut d = Dfpn::new(&tt, 1, ProveOpts::default());
    let replies = d.root_replies(&mut p);
    assert!(replies.contains(&(f10 as u16)), "F10 is not a reply: {:?}", replies.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>());
}

/// Random middle-game positions where the side not to move wins by continuous fours after a pass: every move of
/// the side to move near the stones and outside (zone + global counters) must leave a continuous-four win.
/// Before captures were accounted for, about 1 in 500 such moves spoiled the win (all in lines with captures).
#[test]
fn moves_outside_the_zone_leave_the_win() {
    let (fired, tried, ct) = outside_moves(77, 1500, 0);
    println!("{fired} positions with a win after a pass ({ct} using capture threats); {tried} moves outside zone + counters, each still lost");
    assert!(fired > 100);
}

/// The same with Player 2 one capture from a capture win (four captures taken in the corners first): many of
/// the wins after a pass then use capture threats.
#[test]
fn moves_outside_the_zone_leave_the_win_near_capture_win() {
    let (fired, tried, ct) = outside_moves(78, 1500, 4);
    println!("{fired} positions with a win after a pass ({ct} using capture threats); {tried} moves outside zone + counters, each still lost");
    assert!(fired > 100 && ct > 20);
}

/// Returns (positions with a win after a pass, moves checked, positions whose win used a capture threat). A move
/// whose check runs out of budget is not counted: with capture threats the continuous-four search is wider, and
/// the first version of this check (a 200,000-node search on a 2^10 failure table) ran out on a real win.
fn outside_moves(seed: u64, games: usize, caps: usize) -> (usize, usize, usize) {
    let mut rng = pente_core::play::Rng(seed);
    let (mut fired, mut tried, mut ct) = (0, 0, 0);
    for g in 0..games {
        let mut p = Position::new(false);
        for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
            // Player 1, Player 2, Player 1, and Player 2 captures the pair
            for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
                p.make(c);
            }
        }
        let start = p.move_count;
        while p.winner == 0 && p.move_count < start + 10 + (g % 14) {
            let mut near: Vec<usize> =
                p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || (p.near[0][c] > 0 && (caps == 0 || cheb(c, CENTER) <= 7))).collect();
            if near.is_empty() {
                near.push(CENTER);
            }
            p.make(near[rng.below(near.len())]);
        }
        let me = p.to_move;
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || Vcf::new(20_000).with_capture_threats(false).solve(&mut p.clone(), 10).is_some() {
            continue;
        }
        let mut q = p.clone();
        flip_side(&mut q);
        let mut v = Vcf::with_bits(20_000, 20);
        if v.solve_zone(&mut q, 10).is_none() {
            continue;
        }
        ct += (v.last_ct > 0) as usize;
        let mut z = v.zone().clone();
        global_counters(&p, me, &mut z);
        fired += 1;
        for c in p.legal_moves() {
            if z.contains(&(c as u16)) || p.near[1][c] == 0 {
                continue;
            }
            let mut r = p.clone();
            r.make(c);
            let mut v = Vcf::with_bits(1_000_000, 18).with_capture_opens(true);
            let won = r.winner == 3 - me || r.winning_move(3 - me).is_some() || v.solve(&mut r, 12).is_some();
            if !won && v.nodes > v.limit {
                continue;
            }
            tried += 1;
            assert!(won, "game {g}: {} outside the zone spoils the win ({})", cell_name(c), p.moves().iter().map(|&m| cell_name(m)).collect::<Vec<_>>().join(" "));
        }
    }
    (fired, tried, ct)
}

#[test]
fn zone_holds_windows_cleared_by_captures() {
    // Player 1 to move; Player 2 (the attacker here) wins by continuous fours after a pass, in a line where
    // Player 1's blocks capture twice (K9 takes H9 J9, G8 takes H8 J8). The capture of J8 clears the diagonal
    // F5 G6 H7 J8 K9, so a Player 1 stone on F5 turns the block G8 into a Player 1 four and the line fails
    // (likewise L10 and K7). The zone used to miss them: a window blocked when the block was played but cleared
    // by a later capture. Checked with fours only: with `capture_opens` Player 2 still wins after K7 (K8, a
    // capture that opens a four; proven by a full-width check as in tests/capture_threats.rs).
    let mut p = pos("K10 J10 L9 H10 K8 M8 N7 L7 G9 L8 J8 H8 H11 F9 H7 H9 G6 J11");
    assert_eq!(p.to_move, 1);
    let mut q = p.clone();
    flip_side(&mut q);
    assert!(Vcf::new(100_000).with_capture_threats(false).solve(&mut q, 10).is_some(), "Player 2 wins after a pass");
    let tt = Table::with_bytes(1 << 22);
    let mut d = Dfpn::new(&tt, 2, ProveOpts { capture_threats: false, ..Default::default() });
    let replies = d.root_replies(&mut p);
    for s in ["F5", "L10", "K7"] {
        let c = parse_cell(s).unwrap();
        let mut r = p.clone();
        r.make(c);
        assert!(Vcf::new(1_000_000).with_capture_threats(false).solve(&mut r, 12).is_none(), "{s} spoils the win");
        assert!(replies.contains(&(c as u16)), "{s} is not a reply: {:?}", replies.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>());
    }
    // with capture threats (the default) and with `capture_opens`, each of them is a reply or leaves Player 2 a
    // win
    for opens in [false, true] {
        let mut d = Dfpn::new(&tt, 2, ProveOpts { capture_opens: opens, ..Default::default() });
        let replies = d.root_replies(&mut p);
        for s in ["F5", "L10", "K7"] {
            let c = parse_cell(s).unwrap();
            let mut r = p.clone();
            r.make(c);
            assert!(replies.contains(&(c as u16)) || Vcf::new(1_000_000).with_capture_opens(opens).solve(&mut r, 12).is_some(), "{s} ({opens})");
        }
    }
}
