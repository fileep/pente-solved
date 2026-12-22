//! Mutation tests (feature `mutants`; build with `--profile mutants` so the binary never replaces the official
//! checker): each mutant breaks one rule or one check. Kill criterion: some golden's verdict FLIPS against the
//! real checker's (a true golden goes from accepted to rejected, or a false golden from rejected to accepted).
//! Permissive mutants (the dangerous kind) can only be killed by false goldens.
#![cfg(feature = "mutants")]
mod common;
use common::*;
use std::sync::atomic::Ordering::Relaxed;

const MUTANTS: [(u32, &str); 35] = [
    (1, "no captures"),
    (2, "an overline does not win"),
    (3, "the anti-diagonal is ignored"),
    (4, "the diagonal is ignored"),
    (5, "six pairs needed"),
    (6, "a move into a flanked gap is captured"),
    (7, "Player 2's horizontal fives ignored"),
    (8, "Player 2's vertical fives ignored"),
    (9, "Player 2's diagonal fives ignored"),
    (10, "Player 2's anti-diagonal fives ignored"),
    (11, "Player 2's captures ignored"),
    (12, "Player 2's 5th pair does not win"),
    (13, "Player 2's fives ignored"),
    (14, "X O X and X O O O X capture"),
    (15, "rows wrap at the edge"),
    (16, "captures towards east not counted"),
    (17, "Player 2's overline does not win"),
    (21, "the reply loop skips cell 360"),
    (22, "the reply loop skips cell 0"),
    (23, "DEF does not test that the reply captures nothing"),
    (24, "DEF does not test that the reply is not the default"),
    (25, "a segment may refer to itself"),
    (26, "REF ignores capture counts"),
    (27, "REF ignores the side to move"),
    (28, "the last segment need not be the root"),
    (29, "Player 2 replies are not tested for a win"),
    (30, "template DEFs are not checked"),
    (31, "P1WIN claims are not checked"),
    (33, "moves on occupied cells are legal"),
    (34, "the first move may be anywhere"),
    (35, "a Player 1 item is not tested for Player 1 to move"),
    (36, "a P2D default is not tested at all"),
    (37, "a P2D default is not tested for legality"),
    (38, "a Player 2 node with no empty cell passes"),
    (39, "REF compares in the inverse direction"),
];

#[test]
fn every_mutant_flips_some_golden() {
    let goldens = read_goldens();
    certcheck::MUTANT.store(0, Relaxed);
    let real: Vec<String> = goldens.iter().map(|(_, b, _)| verdict(b)).collect();
    for ((f, _, e), v) in goldens.iter().zip(&real) {
        assert_eq!(v, e, "{f}: the real checker's verdict differs from golden.txt");
    }
    let mut survivors = Vec::new();
    for (k, what) in MUTANTS {
        certcheck::MUTANT.store(k, Relaxed);
        let mut flips = Vec::new();
        for ((f, b, _), rv) in goldens.iter().zip(&real) {
            let mv = verdict(b);
            let r_ok = !rv.starts_with("REJECTED");
            let m_ok = !mv.starts_with("REJECTED");
            if r_ok != m_ok {
                flips.push(format!("{f} ({rv} -> {mv})"));
            }
        }
        certcheck::MUTANT.store(0, Relaxed);
        println!("mutant {k:2} {what}: {} flips: {}", flips.len(), flips.join(", "));
        if flips.is_empty() {
            survivors.push(format!("{k} ({what})"));
        }
    }
    assert!(survivors.is_empty(), "mutants no golden kills: {survivors:?}");
}

#[test]
fn the_binary_refuses_to_run_as_a_mutant_build() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_certcheck")).args(["check", "-"]).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
}
