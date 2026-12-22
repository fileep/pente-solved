//! Feature `capfacts` (A15 change 1, docs/lab/a15-capfacts.md): the capture facts in the segment-delta table, and
//! the make's incremental capture pattern counters (`Position::cc`, `Position::ct`) against a recount from the
//! board after every make and undo (full, light and line-word makes), along random games biased toward captures:
//! double captures, captures of a stone that just captured, captures that leave new capture patterns behind, and
//! games along the edges and in the corners.
#![cfg(feature = "capfacts")]
use pente_core::bitboard::*;
use pente_core::board::*;
use pente_core::play::Rng;

/// Every segment index a line can show, against a count on an explicit line of cells: for each line length and
/// centre position, every assignment (empty, mover, other) of the on-board cells within 4 of the centre.
#[test]
fn segment_table_capture_facts_exhaustive() {
    let bt = bb_tables();
    let (mut cases, mut nonzero) = (0u64, 0u64);
    for l in 1..=19i32 {
        let off = 0xFu32 | (0xF << (4 + l));
        for j in 0..l {
            let nb: Vec<i32> = (-4..=4).filter(|&d| d != 0 && j + d >= 0 && j + d < l).collect();
            let n = nb.len() as u32;
            for code in 0..3u32.pow(n) {
                // line cells by line position + 8 (positions -8 .. l + 7): OFF outside the line
                let mut cell = vec![OFF; (l + 16) as usize];
                for q in 0..l {
                    cell[(q + 8) as usize] = EMPTY;
                }
                let (mut m, mut o) = (off, off);
                let mut x = code;
                for &d in &nb {
                    let v = (x % 3) as u8;
                    x /= 3;
                    cell[(j + d + 8) as usize] = v;
                    if v == 1 {
                        m |= 1 << (j + d + 4);
                    } else if v == 2 {
                        o |= 1 << (j + d + 4);
                    }
                }
                let e = bt.dt[seg_index(m, o, j as u32)];
                let (dcp, dco, dirs) = cap_facts(e);
                // capture patterns of colour a on the whole line: an empty cell, two of the other, one of a
                let pats = |cell: &[u8], a: u8| -> i32 {
                    let b = 3 - a;
                    let mut k = 0;
                    for x in 3..cell.len() - 3 {
                        if cell[x] != EMPTY {
                            continue;
                        }
                        k += (cell[x + 1] == b && cell[x + 2] == b && cell[x + 3] == a) as i32;
                        k += (cell[x - 1] == b && cell[x - 2] == b && cell[x - 3] == a) as i32;
                    }
                    k
                };
                let c = (j + 8) as usize;
                let (p0, o0) = (pats(&cell, 1), pats(&cell, 2));
                let mut after = cell.clone();
                after[c] = 1;
                let (p1, o1) = (pats(&after, 1), pats(&after, 2));
                let up = (cell[c + 1] == 2 && cell[c + 2] == 2 && cell[c + 3] == 1) as u32;
                let down = (cell[c - 1] == 2 && cell[c - 2] == 2 && cell[c - 3] == 1) as u32;
                assert_eq!(
                    (dcp, dco, dirs),
                    (p1 - p0, o1 - o0, up | (down << 1)),
                    "line length {l}, centre {j}, cells {:?}",
                    &cell[8..(l + 8) as usize]
                );
                cases += 1;
                nonzero += (dcp != 0 || dco != 0 || dirs != 0) as u64;
            }
        }
    }
    eprintln!("segment table: {cases} cases, {nonzero} with a capture fact");
    assert!(nonzero > 0);
}

/// Coverage of the random games.
#[derive(Default, Debug)]
struct Stats {
    checks: u64,
    captures: u64,
    double_captures: u64,
    recaptures: u64,
    recreated: u64,
    edge_patterns: u64,
    corner_games: u64,
}

/// The counters and every capture query against the board, in position p.
fn check(p: &Position, st: &mut Stats) {
    if let Err(e) = p.check_capfacts() {
        panic!("{e} at {:?}", p.moves());
    }
    let t = tables();
    let bt = bb_tables();
    for c in 1..=2u8 {
        assert_eq!(p.capture_count_bb(c), p.capture_threats_scan(c), "capture_count_bb({c}) at {:?}", p.moves());
        assert_eq!(p.has_capture_bb(c), p.find_capture_scan(c).is_some(), "has_capture_bb({c}) at {:?}", p.moves());
        assert_eq!(p.find_capture_bb(c), p.find_capture_scan(c), "find_capture_bb({c}) at {:?}", p.moves());
        let (mut a, mut b) = (Vec::new(), Vec::new());
        p.capture_moves_bb(c, &mut a);
        p.capture_moves_scan(c, &mut b);
        assert_eq!(a, b, "capture_moves({c}) at {:?}", p.moves());
        // the slot mask: the lines holding a capture cell of c, from the board
        let mut slots = 0u128;
        for &x in &t.onboard {
            let x = x as usize;
            if p.board[x] != EMPTY {
                continue;
            }
            for (di, d) in DIRS8.into_iter().enumerate() {
                let (x1, x2, x3) = ((x as isize + d) as usize, (x as isize + 2 * d) as usize, (x as isize + 3 * d) as usize);
                if p.board[x1] == 3 - c && p.board[x2] == 3 - c && p.board[x3] == c {
                    slots |= 1u128 << bt.geo[x][di / 2].0;
                    let (cx, cy) = (col_of(x), row_of(x));
                    if cx == 0 || cy == 0 || cx == 18 || cy == 18 {
                        st.edge_patterns += 1;
                    }
                }
            }
        }
        assert_eq!(p.capture_slots_bb(c), slots, "capture_slots_bb({c}) at {:?}", p.moves());
    }
    st.checks += 1;
}

/// An empty on-board cell for the side to move: often a capture, else next to a stone (pairs, flanks), sometimes
/// anywhere near the zone (x0, y0).
fn pick(p: &Position, rng: &mut Rng, x0: i32, y0: i32) -> Option<usize> {
    let t = tables();
    let mut caps = Vec::new();
    p.capture_moves_scan(p.to_move, &mut caps);
    if !caps.is_empty() && rng.below(2) == 0 {
        return Some(caps[rng.below(caps.len())] as usize);
    }
    let empty: Vec<usize> = t.onboard.iter().map(|&c| c as usize).filter(|&c| p.board[c] == EMPTY).collect();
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

/// Makes m with the given make (0 full, 1 light, 2 line words), records what it captured, checks.
fn make(p: &mut Position, m: usize, kind: u32, prev: &mut Vec<usize>, st: &mut Stats) {
    let before = p.board;
    match kind {
        0 => p.make(m),
        1 => p.make_light(m),
        _ => p.make_bb(m),
    }
    let gone: Vec<usize> = (0..SIZE).filter(|&c| before[c] != EMPTY && before[c] != OFF && p.board[c] == EMPTY).collect();
    if !gone.is_empty() {
        st.captures += 1;
        if gone.len() >= 4 {
            st.double_captures += 1;
        }
        // a capture of the stone that just captured, or from a cell the last capture emptied
        let mv = p.moves();
        if prev.contains(&m) || (!prev.is_empty() && mv.len() >= 2 && gone.contains(&mv[mv.len() - 2])) {
            st.recaptures += 1;
        }
        // the emptied cells are capture cells again (for either colour)
        let mut cells = Vec::new();
        p.capture_moves_scan(1, &mut cells);
        p.capture_moves_scan(2, &mut cells);
        if gone.iter().any(|&g| cells.contains(&(g as u16))) {
            st.recreated += 1;
        }
    }
    *prev = gone;
    check(p, st);
}

fn undo(p: &mut Position, kind: u32, st: &mut Stats) {
    match kind {
        0 => p.undo(),
        1 => p.undo_light(),
        _ => p.undo_bb(),
    }
    check(p, st);
}

#[test]
fn capfacts_counters_match_recount() {
    let mut st = Stats::default();
    let games = if cfg!(debug_assertions) { 90u64 } else { 400 };
    for g in 0..games {
        let mut rng = Rng(0x5eed_cafe ^ (g * 7919));
        let mut p = Position::new(false);
        // a third of the games in the centre, a third along an edge, a third in a corner
        let (x0, y0) = match g % 3 {
            0 => (9, 9),
            1 => (if rng.below(2) == 0 { 0 } else { 18 }, rng.below(19) as i32),
            _ => {
                st.corner_games += 1;
                (if rng.below(2) == 0 { 1 } else { 17 }, if rng.below(2) == 0 { 1 } else { 17 })
            }
        };
        let first = idx(x0 as usize, y0 as usize);
        let mut prev = Vec::new();
        make(&mut p, first, 0, &mut prev, &mut st);
        let len = 40 + rng.below(80);
        while p.winner == 0 && p.move_count < len {
            let Some(m) = pick(&p, &mut rng, x0, y0) else { break };
            make(&mut p, m, 0, &mut prev, &mut st);
            // an excursion of light or line-word makes (captures of captures), then back
            if p.winner == 0 && rng.below(2) == 0 {
                let kind = 1 + rng.below(2) as u32;
                let mut n = 0;
                let mut ex_prev = prev.clone();
                for _ in 0..1 + rng.below(8) {
                    if p.winner != 0 {
                        break;
                    }
                    let Some(m) = pick(&p, &mut rng, x0, y0) else { break };
                    make(&mut p, m, kind, &mut ex_prev, &mut st);
                    n += 1;
                }
                for _ in 0..n {
                    undo(&mut p, kind, &mut st);
                }
            }
        }
        while p.move_count > 0 {
            undo(&mut p, 0, &mut st);
        }
        assert_eq!(p.ct, [0; 3]);
    }
    eprintln!("{st:?}");
    assert!(st.captures > 1000 && st.double_captures > 0 && st.recaptures > 0 && st.recreated > 0 && st.edge_patterns > 0);
}
