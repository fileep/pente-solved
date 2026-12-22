//! Feature `fusedkey` (A15 change 2, docs/lab/a15-change2.md): the fused scoring table `lfx` and the integer move
//! keys of the continuous-four solver, against `eval::move_score_line` (the board version):
//!
//! * every segment index a line can show, on a real board line of every orientation and every phantom shape, at
//!   every capture count 0-4 of both sides and for both colours: the key's score equals `move_score_line` exactly,
//!   and the table's window part equals the window sum of an explicit line of cells;
//! * random games (from the suite roots, the centre, the edges and the corners, biased toward captures): at every
//!   position, for both colours, the keys of all empty cells sort in exactly the order of the f64 keys
//!   `move_score_line - c * 1e-6` that the solver sorted before.
#![cfg(feature = "fusedkey")]
use pente_core::bitboard::*;
use pente_core::board::*;
use pente_core::eval::move_score_line;
use pente_core::play::Rng;
use std::collections::HashSet;

/// The segment indices a line can show: every line length and centre position, every assignment (empty, mover,
/// other) of the on-board cells within 4 of the centre (as tests/capfacts.rs).
fn all_segment_indices() -> HashSet<usize> {
    let mut set = HashSet::new();
    for l in 1..=19i32 {
        let off = 0xFu32 | (0xF << (4 + l));
        for j in 0..l {
            let nb: Vec<i32> = (-4..=4).filter(|&d| d != 0 && j + d >= 0 && j + d < l).collect();
            for code in 0..3u32.pow(nb.len() as u32) {
                let (mut m, mut o, mut x) = (off, off, code);
                for &d in &nb {
                    match x % 3 {
                        1 => m |= 1 << (j + d + 4),
                        2 => o |= 1 << (j + d + 4),
                        _ => {}
                    }
                    x /= 3;
                }
                set.insert(seg_index(m, o, j as u32));
            }
        }
    }
    set
}

/// Every segment index on a real board line: for each orientation and each shape of the segment (how many of its
/// cells below and above the centre are off the board), one cell of that shape; every assignment of the line's
/// on-board cells within 4 of it, written into the board and the line words; then every capture count of both sides
/// and both colours. `move_key_bb`'s score must equal `move_score_line` (which reads the board), its cell must be c,
/// and the entry's window part must equal the window sum (`LINE_F`) on the explicit line.
#[test]
fn lfx_exhaustive_against_move_score_line() {
    let bt = bb_tables();
    let t = tables();
    let mut p = Position::new(false);
    let mut shapes = HashSet::new();
    let mut seen = HashSet::new();
    let (mut cases, mut evals) = (0u64, 0u64);
    // nonzero counts per shape kind (CAP, THR, SAVE, EXP) over the visited indices, and the largest per line
    let (mut kinds, mut maxf) = ([0u64; 4], [0u64; 4]);
    for &c in &t.onboard {
        let c = c as usize;
        for (k, &(slot, j)) in bt.geo[c].iter().enumerate() {
            let (s, j) = (slot as usize, j as i32);
            let len = (0..19).filter(|&q| bt.slot_cell[s][q + 4] != u16::MAX).count() as i32;
            let (lo, hi) = ((4 - j).max(0), (4 - (len - 1 - j)).max(0));
            if !shapes.insert((k, lo, hi)) {
                continue;
            }
            let nb: Vec<i32> = (-4..=4).filter(|&d| d != 0 && j + d >= 0 && j + d < len).collect();
            let (lw1, lw2) = (p.lw[1][s], p.lw[2][s]);
            assert_eq!(lw1, bt.off[s]);
            for code in 0..3u32.pow(nb.len() as u32) {
                // the line as cells, by line position + 8: OFF outside it
                let mut cell = vec![OFF; (len + 16) as usize];
                for q in 0..len {
                    cell[(q + 8) as usize] = EMPTY;
                }
                let (mut m, mut o, mut x) = (lw1, lw2, code);
                for &d in &nb {
                    let v = (x % 3) as u8;
                    x /= 3;
                    let q = j + d;
                    cell[(q + 8) as usize] = v;
                    p.board[bt.slot_cell[s][(q + 4) as usize] as usize] = v;
                    match v {
                        1 => m |= 1 << (q + 4),
                        2 => o |= 1 << (q + 4),
                        _ => {}
                    }
                }
                p.lw[1][s] = m;
                p.lw[2][s] = o;
                let i = seg_index(m, o, j as u32);
                seen.insert(i);
                let e = bt.lfx[i];
                for f in 0..4 {
                    let v = (e >> (32 + 4 * f)) & 15;
                    kinds[f] += (v != 0) as u64;
                    maxf[f] = maxf[f].max(v);
                }
                // the window part: the five windows through the centre that lie on the line
                let mut v = 0i32;
                for st in j - 4..=j {
                    if st < 0 || st + 4 >= len {
                        continue;
                    }
                    let w = &cell[(st + 8) as usize..(st + 13) as usize];
                    v += LINE_F[w.iter().filter(|&&x| x == 1).count()][w.iter().filter(|&&x| x == 2).count()];
                }
                assert_eq!(e as i32, v, "window part, orientation {k}, cell {}, line {:?}", cell_name(c), &cell[8..(len + 8) as usize]);
                for cm in 0..=4u8 {
                    for co in 0..=4u8 {
                        p.captures = [0, cm, co];
                        for me in 1..=2u8 {
                            let key = p.move_key_bb(me, c);
                            let want = move_score_line(&p, c, me, p.line_fresh_bb(me, c));
                            assert_eq!(
                                (key >> 10) as f64,
                                want,
                                "orientation {k}, cell {}, colour {me}, captures {cm} / {co}, line {:?}",
                                cell_name(c),
                                &cell[8..(len + 8) as usize]
                            );
                            assert_eq!(key_cell(key), c);
                            evals += 1;
                        }
                    }
                }
                cases += 1;
                for &d in &nb {
                    p.board[bt.slot_cell[s][(j + d + 4) as usize] as usize] = EMPTY;
                }
            }
            p.lw[1][s] = lw1;
            p.lw[2][s] = lw2;
            p.captures = [0; 3];
        }
    }
    let all = all_segment_indices();
    eprintln!(
        "lfx: {} shapes, {cases} lines, {evals} scores, {} distinct segment indices (all: {}); nonzero CAP / THR / SAVE / EXP: {kinds:?}, largest per line {maxf:?}",
        shapes.len(),
        seen.len(),
        all.len()
    );
    assert_eq!(seen, all, "every segment index a line can show was tested");
    assert!(kinds.iter().all(|&n| n > 0));
    // EXP needs the centre's neighbour on one side to be the mover's and on the other not: at most once per line
    assert_eq!(maxf, [2, 2, 2, 1]);
}

/// Coverage of the order test.
#[derive(Default, Debug)]
struct Stats {
    positions: u64,
    cells: u64,
    /// cells whose score has a capture shape term
    shaped: u64,
    /// cells with equal scores (the order between them decided by the cell)
    ties: u64,
    /// positions where the side scored has 4 captures / the other side has 4
    cap4_me: u64,
    cap4_opp: u64,
    captures: u64,
    /// `noline`: move_score values checked
    noline: u64,
}

/// For both colours, the keys of every empty cell against the f64 keys the solver used: equal scores, and the same
/// order when sorted descending (so the same order for any subset, such as an attacker node's candidates).
fn check_order(p: &Position, st: &mut Stats) {
    let t = tables();
    for me in 1..=2u8 {
        let mut old: Vec<(u16, f64)> = Vec::new();
        let mut new: Vec<i64> = Vec::new();
        for &c in &t.onboard {
            let c = c as usize;
            if p.board[c] != EMPTY {
                continue;
            }
            let s = move_score_line(p, c, me, p.line_fresh_bb(me, c));
            let k = p.move_key_bb(me, c);
            assert_eq!((k >> 10) as f64, s, "score of {} for {me} at {:?}", cell_name(c), p.moves());
            if s != p.line_fresh_bb(me, c) as f64 {
                st.shaped += 1;
            }
            old.push((c as u16, s - c as f64 * 1e-6));
            new.push(k);
        }
        old.sort_unstable_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        new.sort_unstable_by(|a, b| b.cmp(a));
        let a: Vec<usize> = old.iter().map(|x| x.0 as usize).collect();
        let b: Vec<usize> = new.iter().map(|&k| key_cell(k)).collect();
        assert_eq!(a, b, "order for {me} at {:?}", p.moves());
        st.ties += new.windows(2).filter(|w| w[0] >> 10 == w[1] >> 10).count() as u64;
        st.cells += new.len() as u64;
        st.cap4_me += (p.captures[me as usize] == 4) as u64;
        st.cap4_opp += (p.captures[3 - me as usize] == 4) as u64;
    }
    st.positions += 1;
}

/// An empty on-board cell for the side to move: often a capture, else next to a stone, sometimes anywhere near the
/// zone (x0, y0).
fn pick(p: &Position, rng: &mut Rng, x0: i32, y0: i32) -> Option<usize> {
    let t = tables();
    let mut caps = Vec::new();
    p.capture_moves_scan(p.to_move, &mut caps);
    caps.retain(|&c| p.is_legal(c as usize));
    if !caps.is_empty() && rng.below(2) == 0 {
        return Some(caps[rng.below(caps.len())] as usize);
    }
    let empty: Vec<usize> = t.onboard.iter().map(|&c| c as usize).filter(|&c| p.is_legal(c)).collect();
    let near: Vec<usize> = empty
        .iter()
        .copied()
        .filter(|&c| DIRS8.iter().any(|&d| {
            let b = p.board[(c as isize + d) as usize];
            b == 1 || b == 2
        }))
        .collect();
    if !near.is_empty() && rng.below(5) != 0 {
        return Some(near[rng.below(near.len())]);
    }
    let zone: Vec<usize> =
        empty.iter().copied().filter(|&c| (col_of(c) - x0).abs() <= 3 && (row_of(c) - y0).abs() <= 3).collect();
    if !zone.is_empty() {
        return Some(zone[rng.below(zone.len())]);
    }
    if empty.is_empty() { None } else { Some(empty[rng.below(empty.len())]) }
}

/// `noline`: after a full make, `move_score` (now from the line words) against `move_score_line` with the window
/// part from the window counts (`line_fresh`, independent of the line words), at every empty cell for both colours.
#[cfg(feature = "noline")]
fn check_move_score(p: &Position, st: &mut Stats) {
    for &c in &tables().onboard {
        let c = c as usize;
        if p.board[c] != EMPTY {
            continue;
        }
        for me in 1..=2u8 {
            let want = move_score_line(p, c, me, p.line_fresh(me, c));
            assert_eq!(pente_core::eval::move_score(p, c, me), want, "move_score of {} for {me} at {:?}", cell_name(c), p.moves());
            st.noline += 1;
        }
    }
}

/// The roots of the screen and ab5 suites (docs/lab/suite).
const ROOTS: [&str; 9] = [
    "K10 J11 H10 J9 J10",
    "K10 J11 H10 J7 J10",
    "K10 J11 H10 M11 J10",
    "K10 J11 H10 N10 J10",
    "K10 J11 H10 K14 J10",
    "K10 J11 H10 N8 J10",
    "K10 J11 H10 M14 J10",
    "K10 J11 H10 J12 J10",
    "K10 J11 H10 H9",
];

#[test]
fn move_key_order_matches_f64_order() {
    let mut st = Stats::default();
    let games = if cfg!(debug_assertions) { 60u64 } else { 400 };
    for g in 0..games {
        let mut rng = Rng(0xf05e_d4e7 ^ (g * 7919));
        let mut p = Position::new(false);
        // a root of the suites, the centre, an edge or a corner
        let (x0, y0) = match g % 4 {
            0 => {
                for m in ROOTS[(g / 4) as usize % ROOTS.len()].split_whitespace() {
                    p.make(parse_cell(m).unwrap());
                }
                (9, 9)
            }
            1 => (9, 9),
            2 => (if rng.below(2) == 0 { 0 } else { 18 }, rng.below(19) as i32),
            _ => (if rng.below(2) == 0 { 1 } else { 17 }, if rng.below(2) == 0 { 1 } else { 17 }),
        };
        if p.move_count == 0 {
            p.make(idx(x0 as usize, y0 as usize));
        }
        check_order(&p, &mut st);
        let len = 40 + rng.below(80);
        while p.winner == 0 && p.move_count < len {
            let Some(m) = pick(&p, &mut rng, x0, y0) else { break };
            let n = p.n_stones;
            p.make(m);
            st.captures += (p.n_stones < n + 1) as u64;
            if p.winner != 0 {
                break;
            }
            check_order(&p, &mut st);
            #[cfg(feature = "noline")]
            check_move_score(&p, &mut st);
            // an excursion of line-word makes (the solver's make), checked at every step, then back
            if rng.below(3) == 0 {
                let mut k = 0;
                for _ in 0..1 + rng.below(6) {
                    let Some(m) = pick(&p, &mut rng, x0, y0) else { break };
                    p.make_bb(m);
                    k += 1;
                    if p.winner != 0 {
                        break;
                    }
                    check_order(&p, &mut st);
                }
                for _ in 0..k {
                    p.undo_bb();
                }
            }
        }
    }
    eprintln!("{st:?}");
    assert!(st.positions > 1000 && st.shaped > 0 && st.ties > 0 && st.cap4_me > 0 && st.cap4_opp > 0);
    assert!(cfg!(not(feature = "noline")) || st.noline > 0);
}
