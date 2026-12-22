//! Differential test of the checker's rules (certcheck::rules) against the engine's (board.rs), on threat-dense
//! free-rule games: at sampled plies EVERY empty cell is played by both (all 361 cells, the captures, the side to
//! move and the win compared), and the legal sets are compared. Coverage counters with floors make sure the rare,
//! soundness-relevant cases (fives on every axis for both colours, overlines, 5th pairs, 3 -> 5 double captures,
//! captures in every direction and at the edge, moves into flanked gaps) are actually exercised.
//! CERT_DIFF_GAMES scales the run (default 40 games of up to 150 plies). A second test injects the rare patterns
//! directly (fives and overlines on every axis for both colours, single, double and triple captures from 3 or 4
//! pairs, moves into flanked gaps, a quarter of them by the border) into cluttered positions and again compares
//! every empty cell (CERT_INJECT_TRIALS, default 3000).
use super::recheck::{from_chk, to_chk};
use certcheck::rules as cr;
use pente_core::board::*;
use pente_core::play::Rng;

fn cpos(p: &Position) -> cr::Pos {
    let mut q = cr::Pos { cells: [0; 361], cap1: p.captures[1], cap2: p.captures[2], to_move: p.to_move };
    for c in 0..361u16 {
        q.cells[c as usize] = p.board[from_chk(c)];
    }
    q
}

#[derive(Default, Debug)]
struct Cov {
    cells: u64,
    five_axis: [[u64; 4]; 3],
    overline: [u64; 3],
    fifth_pair: [u64; 3],
    double_to_five: u64,
    cap_dir: [u64; 8],
    cap_edge: u64,
    gap_moves: u64,
    plies: u64,
}

/// Plays empty cell i (checker cell) for the side to move with both rule sets and asserts the same result: the win
/// flag, all 361 cells, both capture counts and the side to move. Counts the rare cases in `cov`.
fn compare_cell(c: &cr::Pos, p: &mut Position, i: u16, cov: &mut Cov, ctx: &str) {
    let me = c.to_move;
    assert_eq!(p.to_move, me, "{ctx}: side to move");
    let won_c = cr::wins_at(c, me, i);
    let ncap = cr::count_caps(c, i, me);
    let q = cr::play(c, i);
    p.make(from_chk(i));
    let won_e = p.winner == me;
    assert_eq!(won_c, won_e, "{ctx}: win differs at {}", cr::cell_name(i));
    assert_eq!(q.cap1, p.captures[1], "{ctx}: cap1 after {}", cr::cell_name(i));
    assert_eq!(q.cap2, p.captures[2], "{ctx}: cap2 after {}", cr::cell_name(i));
    assert_eq!(q.to_move, p.to_move, "{ctx}: side to move after {}", cr::cell_name(i));
    for k in 0..361u16 {
        assert_eq!(q.cells[k as usize], p.board[from_chk(k)], "{ctx}: after {} cell {} differs", cr::cell_name(i), cr::cell_name(k));
    }
    p.undo();
    cov.cells += 1;
    if won_c {
        for a in 0..4 {
            let len = 1 + cr::run(c, i, 2 * a, me) + cr::run(c, i, 2 * a + 1, me);
            if len >= 5 {
                cov.five_axis[me as usize][a] += 1;
            }
            if len >= 6 {
                cov.overline[me as usize] += 1;
            }
        }
        if cr::cap_of(c, me) + ncap >= 5 {
            cov.fifth_pair[me as usize] += 1;
            if ncap >= 2 && cr::cap_of(c, me) == 3 {
                cov.double_to_five += 1;
            }
        }
    }
    for d in 0..8 {
        if cr::captures_dir(c, i, d, me) {
            cov.cap_dir[d] += 1;
            let cells = [Some(i), cr::walk(i, d, 1), cr::walk(i, d, 2), cr::walk(i, d, 3)];
            if cells.iter().flatten().any(|&x| {
                let (cx, cy) = (x % 19, x / 19);
                cx == 0 || cy == 0 || cx == 18 || cy == 18
            }) {
                cov.cap_edge += 1;
            }
        }
    }
    let o = cr::other(me);
    if (0..8).any(|d| cr::at(c, cr::walk(i, d, 1)) == me && cr::at(c, cr::walk(i, d, 2)) == o && cr::at(c, cr::walk(i, d ^ 1, 1)) == o) {
        cov.gap_moves += 1;
    }
}

/// An engine position with exactly q's stones, capture counts and side to move: the stones are placed by make (the
/// side set per stone) in an order in which no placement captures or wins; None if the greedy order finds none.
fn engine_of(q: &cr::Pos) -> Option<Position> {
    let mut p = Position::new(false);
    let mut left: Vec<u16> = (0..361u16).filter(|&c| q.cells[c as usize] != 0).collect();
    while !left.is_empty() {
        let mut progress = false;
        let mut k = 0;
        while k < left.len() {
            let c = left[k];
            p.to_move = q.cells[c as usize];
            p.make(from_chk(c));
            if p.last_captured() == 0 && p.winner == 0 {
                left.swap_remove(k);
                progress = true;
            } else {
                p.undo();
                k += 1;
            }
        }
        if !progress {
            return None;
        }
    }
    p.captures[1] = q.cap1;
    p.captures[2] = q.cap2;
    p.to_move = q.to_move;
    Some(p)
}

#[test]
fn checker_rules_equal_engine_rules() {
    let games: usize = std::env::var("CERT_DIFF_GAMES").ok().and_then(|v| v.parse().ok()).unwrap_or(40);
    let mut rng = Rng(0xC0FFEE);
    let mut cov = Cov::default();
    let t0 = std::time::Instant::now();
    for g in 0..games {
        let mut p = Position::new(false);
        p.make(CENTER);
        let edge = g % 4 == 0;
        for ply in 0..150 {
            if p.winner != 0 {
                break;
            }
            let c = cpos(&p);
            // legal sets
            for i in 0..361u16 {
                assert_eq!(cr::legal(&c, i), p.is_legal(from_chk(i)), "game {g} ply {ply} cell {}", cr::cell_name(i));
            }
            let me = p.to_move;
            let sample = ply % 3 == 0 || p.captures[1] >= 3 || p.captures[2] >= 3 || p.n4(1) > 0 || p.n4(2) > 0;
            let mut quiet = Vec::new();
            let mut capt = Vec::new();
            let mut near = Vec::new();
            let mut edgey = Vec::new();
            for i in 0..361u16 {
                if c.cells[i as usize] != 0 {
                    continue;
                }
                let won_c = cr::wins_at(&c, me, i);
                let ncap = cr::count_caps(&c, i, me);
                if sample {
                    compare_cell(&c, &mut p, i, &mut cov, &format!("game {g} ply {ply}"));
                }
                if won_c {
                    continue;
                }
                quiet.push(i);
                if ncap > 0 {
                    capt.push(i);
                }
                if (0..8).any(|d| matches!(cr::step(i, d), Some(n) if c.cells[n as usize] != 0)) {
                    near.push(i);
                }
                let (x, y) = (i % 19, i / 19);
                if x < 3 || y < 3 || x > 15 || y > 15 {
                    edgey.push(i);
                }
            }
            if sample {
                cov.plies += 1;
            }
            if quiet.is_empty() {
                break;
            }
            // threat-dense play: winning moves skipped (so fours, capture threats and capture counts pile up);
            // half the moves capture when possible, a quarter touch a stone, a quarter anywhere (edge games: by
            // the border); now and then a winning move ends the game
            let wins: Vec<u16> = (0..361u16).filter(|&i| c.cells[i as usize] == 0 && cr::wins_at(&c, me, i)).collect();
            let r = rng.below(100);
            let m = if !wins.is_empty() && r < 3 {
                wins[rng.below(wins.len())]
            } else if r < 50 && !capt.is_empty() {
                capt[rng.below(capt.len())]
            } else if r < 75 && !near.is_empty() {
                near[rng.below(near.len())]
            } else if edge && !edgey.is_empty() {
                edgey[rng.below(edgey.len())]
            } else {
                quiet[rng.below(quiet.len())]
            };
            p.make(from_chk(m));
        }
    }
    println!("{games} games, {:.1} s: {cov:?}", t0.elapsed().as_secs_f64());
    // floors (default run, deterministic): the cases random threat-dense play reaches by itself; the rarest ones
    // (3 -> 5 double captures, fives on every axis many times over) are injected by the next test
    for colour in 1..=2 {
        for a in 0..4 {
            assert!(cov.five_axis[colour][a] >= 20, "fives of colour {colour} on axis {a}: {}", cov.five_axis[colour][a]);
        }
        assert!(cov.overline[colour] >= 10, "overlines of colour {colour}: {}", cov.overline[colour]);
        assert!(cov.fifth_pair[colour] >= 50, "5th pairs of colour {colour}: {}", cov.fifth_pair[colour]);
    }
    for d in 0..8 {
        assert!(cov.cap_dir[d] >= 100, "captures in direction {d}: {}", cov.cap_dir[d]);
    }
    assert!(cov.cap_edge >= 50, "captures touching the edge: {}", cov.cap_edge);
    assert!(cov.gap_moves >= 100, "moves into flanked gaps: {}", cov.gap_moves);
}

/// A cell for an injected pattern: a quarter of the trials within 3 cells of the border.
fn pattern_cell(rng: &mut Rng, edge: bool) -> u16 {
    if !edge {
        return rng.below(361) as u16;
    }
    loop {
        let c = rng.below(361) as u16;
        let (x, y) = (c % 19, c / 19);
        if x < 3 || y < 3 || x > 15 || y > 15 {
            return c;
        }
    }
}

#[test]
fn injected_patterns_equal() {
    let trials: usize = std::env::var("CERT_INJECT_TRIALS").ok().and_then(|v| v.parse().ok()).unwrap_or(3000);
    let mut rng = Rng(0x1A7EC7ED);
    let mut cov = Cov::default();
    let (mut built, mut skipped) = (0u64, 0u64);
    let t0 = std::time::Instant::now();
    for t in 0..trials {
        let me = 1 + (t % 2) as u8;
        let o = cr::other(me);
        let mut q = cr::empty_pos();
        // clutter: up to 14 random stones of both colours
        for _ in 0..rng.below(15) {
            let c = rng.below(361);
            q.cells[c] = 1 + rng.below(2) as u8;
        }
        let c = pattern_cell(&mut rng, t % 4 == 1);
        q.cells[c as usize] = 0;
        let mut ok = true;
        let mut set = |q: &mut cr::Pos, at: Option<u16>, v: u8| match at {
            Some(e) if e != c => q.cells[e as usize] = v,
            _ => ok = false,
        };
        match (t / 2) % 3 {
            0 => {
                // a five (4 others) or an overline (5 others) through c on axis a, split at random
                let a = (t / 6) % 4;
                let others = if rng.below(3) == 0 { 5 } else { 4 };
                let l1 = rng.below(others as usize + 1) as u32;
                for k in 1..=l1 {
                    set(&mut q, cr::walk(c, 2 * a, k), me);
                }
                for k in 1..=(others - l1) {
                    set(&mut q, cr::walk(c, 2 * a + 1, k), me);
                }
            }
            1 => {
                // captures through c in 1 to 3 distinct directions (X O O X with c the mover's new stone)
                let n = 1 + rng.below(3);
                let mut dirs: Vec<usize> = Vec::new();
                while dirs.len() < n {
                    let d = rng.below(8);
                    if !dirs.contains(&d) {
                        dirs.push(d);
                    }
                }
                for &d in &dirs {
                    set(&mut q, cr::walk(c, d, 1), o);
                    set(&mut q, cr::walk(c, d, 2), o);
                    set(&mut q, cr::walk(c, d, 3), me);
                }
            }
            _ => {
                // a move into a flanked gap: O c X O along direction d (the mover's pair is enclosed, and safe)
                let d = rng.below(8);
                set(&mut q, cr::walk(c, d ^ 1, 1), o);
                set(&mut q, cr::walk(c, d, 1), me);
                set(&mut q, cr::walk(c, d, 2), o);
            }
        }
        if !ok {
            skipped += 1;
            continue;
        }
        // capture counts: the mover often at 3 or 4 pairs (so captures reach the 5th, 3 -> 5 by two at once)
        let mine = [0u8, 1, 2, 3, 3, 3, 4, 4][rng.below(8)];
        let theirs = rng.below(5) as u8;
        if me == 1 { (q.cap1, q.cap2) = (mine, theirs) } else { (q.cap1, q.cap2) = (theirs, mine) }
        q.to_move = me;
        let Some(mut p) = engine_of(&q) else {
            skipped += 1;
            continue;
        };
        built += 1;
        for i in 0..361u16 {
            assert_eq!(cr::legal(&q, i), p.is_legal(from_chk(i)), "trial {t}: legal {}", cr::cell_name(i));
            if q.cells[i as usize] == 0 {
                compare_cell(&q, &mut p, i, &mut cov, &format!("trial {t}"));
            }
        }
    }
    println!("{trials} trials ({built} built, {skipped} skipped), {:.1} s: {cov:?}", t0.elapsed().as_secs_f64());
    for colour in 1..=2 {
        for a in 0..4 {
            assert!(cov.five_axis[colour][a] >= 30, "injected fives of colour {colour} on axis {a}: {}", cov.five_axis[colour][a]);
        }
        assert!(cov.overline[colour] >= 30, "injected overlines of colour {colour}: {}", cov.overline[colour]);
        assert!(cov.fifth_pair[colour] >= 100, "injected 5th pairs of colour {colour}: {}", cov.fifth_pair[colour]);
    }
    assert!(cov.double_to_five >= 20, "injected 3 -> 5 double captures: {}", cov.double_to_five);
    for d in 0..8 {
        assert!(cov.cap_dir[d] >= 50, "injected captures in direction {d}: {}", cov.cap_dir[d]);
    }
    assert!(cov.cap_edge >= 50, "injected captures touching the edge: {}", cov.cap_edge);
    assert!(cov.gap_moves >= 100, "injected moves into flanked gaps: {}", cov.gap_moves);
}

#[test]
fn symmetry_tables_equal() {
    let t = tables();
    for s in 0..8u8 {
        for c in 0..361u16 {
            assert_eq!(to_chk(t.sym[s as usize][from_chk(c)] as usize), certcheck::sym::sym_cell(s, c), "symmetry {s} cell {c}");
        }
        assert_eq!(t.sym_inv[s as usize] as u8, certcheck::sym::sym_inv(s));
    }
    // cell conversion and names agree
    for c in 0..361u16 {
        assert_eq!(to_chk(from_chk(c)), c);
        assert_eq!(cell_name(from_chk(c)), cr::cell_name(c));
    }
}
