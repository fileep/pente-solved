//! fast7's exact speed changes (features `snapundo`, `zcount`, `seendedup`, `keys64`), exercised on capture-rich
//! random games. Each change carries its own debug-build check against the code it replaces, and these tests drive
//! those checks:
//!
//! * `snapundo`: every undo compares the make's snapshot with the keys, `bt` and `ct` the old updates give (debug
//!   builds); here also, after each make / undo pair of every kind (full, light, line words), the whole position
//!   (keys, `bt`, `ct`, line words, `sc`, `cc`, stone list) equals its copy from before the make;
//! * `zcount`: every zone membership test is checked against the linear scan, every truncate against a recount, and
//!   every capturing reply's zone note read while made against `note_reply_bb` on a copy (zone list and the whole
//!   position); the test asserts that such notes were checked;
//! * `seendedup`: every list built with the bitset is checked against the linear filter.
//!
//! Run in debug: `cargo test --features bitboard,bb-opt,capfacts,vleaf,noline,keys64,snapundo,zcount,seendedup
//! --test fast7`.
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::{Vcf, capture_threat_moves, flip_side, four_moves};

/// A random game biased toward captures, fours and capture threats, from the centre (Player 1 to move at even plies).
fn random_game(rng: &mut Rng, plies: usize) -> Position {
    let mut p = Position::new(false);
    p.make(CENTER);
    while p.winner == 0 && p.move_count < plies {
        let me = p.to_move;
        let x = rng.f64();
        let mut v = Vec::new();
        if x < 0.35 {
            p.capture_moves(me, &mut v);
        } else if x < 0.6 {
            four_moves(&p, me, &mut v);
            capture_threat_moves(&p, me, &mut v);
        }
        v.retain(|&c| p.is_legal(c as usize));
        let m = if v.is_empty() {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[0][c] > 0).collect();
            let near = if near.is_empty() { p.legal_moves() } else { near };
            near[rng.below(near.len())]
        } else {
            v[rng.below(v.len())] as usize
        };
        p.make(m);
    }
    p
}

/// Everything a make / undo pair must restore, compared field by field.
#[cfg(feature = "bitboard")]
fn same(a: &Position, b: &Position, what: &str) {
    if let Some(d) = a.state_diff(b, false) {
        panic!("{what}: {d} differs");
    }
    assert!(a.keys == b.keys, "{what}: keys");
    assert_eq!(a.bt, b.bt, "{what}: bt");
    assert_eq!(a.lw, b.lw, "{what}: line words");
    assert_eq!(a.sc, b.sc, "{what}: sc");
    #[cfg(feature = "capfacts")]
    {
        assert_eq!(a.ct, b.ct, "{what}: ct");
        assert_eq!(a.cc, b.cc, "{what}: cc");
    }
}

#[cfg(feature = "bitboard")]
#[test]
fn make_undo_restores_everything() {
    let mut rng = Rng(0xf7_0001);
    let mut pairs = 0u64;
    let mut captures = 0u64;
    for g in 0..60 {
        let mut p = random_game(&mut rng, 20 + g % 40);
        if p.winner != 0 {
            p.undo();
        }
        // every legal move of the side to move, with all three kinds of make, one level and two levels deep
        let cells: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[1][c] > 0).collect();
        for &c in &cells {
            for kind in 0..3 {
                let before = p.clone();
                match kind {
                    0 => p.make(c),
                    1 => p.make_light(c),
                    _ => p.make_bb(c),
                }
                captures += (p.last_captured() > 0) as u64;
                if p.winner == 0 && kind == 2 {
                    // a second level: a capture of the other side if there is one
                    let mut v = Vec::new();
                    p.capture_moves_bb(p.to_move, &mut v);
                    if let Some(&d) = v.first() {
                        let mid = p.clone();
                        p.make_bb(d as usize);
                        captures += 1;
                        p.undo_bb();
                        same(&p, &mid, "two levels");
                        pairs += 1;
                    }
                }
                match kind {
                    0 => p.undo(),
                    1 => p.undo_light(),
                    _ => p.undo_bb(),
                }
                same(&p, &before, &format!("game {g}, kind {kind}, {}", cell_name(c)));
                pairs += 1;
            }
        }
    }
    eprintln!("{pairs} make / undo pairs, {captures} of the makes captured");
    assert!(captures > 100, "too few captures to test anything");
}

#[test]
fn zone_solves_with_capturing_replies() {
    let mut rng = Rng(0xf7_0002);
    let mut vcf = Vcf::with_bits(20_000, 16);
    let (mut solves, mut wins) = (0u64, 0u64);
    for g in 0..150 {
        let mut p = random_game(&mut rng, 16 + g % 30);
        if p.winner != 0 {
            continue;
        }
        let before = p.clone();
        for side in 0..2 {
            if side == 1 {
                flip_side(&mut p);
            }
            vcf.limit = 20_000;
            let r = vcf.solve_zone(&mut p, 10);
            solves += 1;
            if r.is_some() {
                wins += 1;
                assert!(!vcf.zone().is_empty());
            } else {
                assert!(vcf.zone().is_empty());
            }
            if side == 1 {
                flip_side(&mut p);
            }
        }
        if let Some(d) = p.state_diff(&before, false) {
            panic!("game {g}: the position after the solves differs in {d}");
        }
    }
    eprintln!("{solves} zone solves, {wins} wins");
    #[cfg(all(feature = "zcount", debug_assertions))]
    {
        let n = pente_core::threat::zcount_reply_checks();
        eprintln!("zcount: {n} zone notes of capturing replies checked against note_reply_bb");
        assert!(n > 0, "no capturing reply was noted: the zcount check did not run");
    }
}
