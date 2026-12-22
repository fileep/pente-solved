//! Feature `bitboard`: the line-word queries give what the board scans give, along random games with captures.
#![cfg(feature = "bitboard")]
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::four_moves;

/// The line-word queries of `p` against the scans of `r` (the same game state, made with full moves).
fn check(p: &Position, r: &Position) {
    r.check_bb().unwrap();
    assert_eq!(p.keys, r.keys);
    assert_eq!(p.winner, r.winner);
    for c in 1..=2u8 {
        let (mut a, mut b) = (Vec::new(), Vec::new());
        p.capture_moves_bb(c, &mut a);
        r.capture_moves_scan(c, &mut b);
        if p.stones[..p.n_stones] == r.stones[..r.n_stones] {
            assert_eq!(a, b, "capture_moves for {c} at {:?}", p.moves());
            assert_eq!(p.find_capture_bb(c), r.find_capture_scan(c));
        }
        a.sort_unstable();
        b.sort_unstable();
        assert_eq!(a, b, "capture cells for {c} at {:?}", p.moves());
        assert_eq!(p.capture_count_bb(c), r.capture_threats_scan(c));
        let (mut a, mut b) = (Vec::new(), Vec::new());
        p.five_cells_bb(c, &mut a);
        r.five_cells_scan(c, &mut b);
        assert_eq!(a, b, "five_cells for {c}");
        let (mut a, mut b) = (Vec::new(), Vec::new());
        p.four_moves_bb(c, &mut a);
        four_moves(r, c, &mut b);
        a.sort_unstable();
        b.sort_unstable();
        assert_eq!(a, b, "four_moves for {c}");
        for &x in &tables().onboard {
            if p.board[x as usize] == EMPTY {
                assert_eq!(p.line_fresh_bb(c, x as usize), r.line_fresh(c, x as usize));
            }
        }
    }
}

#[test]
fn bitboard_queries_match_scans() {
    for g in 0..60u64 {
        let mut rng = Rng(77 + g);
        let mut p = Position::new(false);
        p.make(CENTER);
        while p.winner == 0 && p.move_count < 120 {
            // moves near the stones, often next to them (captures and lines)
            let near: Vec<usize> =
                tables().onboard.iter().map(|&c| c as usize).filter(|&c| p.board[c] == EMPTY && p.near[0][c] > 0).collect();
            let mut caps = Vec::new();
            p.capture_moves_scan(p.to_move, &mut caps);
            let m = if !caps.is_empty() && rng.below(3) == 0 { caps[0] as usize } else { near[rng.below(near.len())] };
            p.make(m);
            check(&p, &p);
            p.check_counters().unwrap();
            // the proximity maps against a rebuild from the moves
            let q = Position::from_moves(&p.moves(), false).unwrap();
            assert!(p.near == q.near, "near after {:?}", p.moves());
            // light moves (line words only) and back
            if rng.below(4) == 0 && p.winner == 0 {
                let before = p.keys;
                let c = near.iter().copied().find(|&c| p.board[c] == EMPTY).unwrap();
                let mut r = p.clone();
                r.make(c);
                p.make_bb(c);
                check(&p, &r);
                p.undo_bb();
                assert_eq!(before, p.keys);
            }
        }
        while p.move_count > 1 {
            p.undo();
            check(&p, &p);
        }
    }
}
