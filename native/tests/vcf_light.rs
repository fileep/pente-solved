//! Light make/undo in the continuous-four solver (`Vcf::light`, `Position::make_light`) and the masked
//! `five_cells` are pure speed-ups: the search must be the same move for move. Checked here on random positions
//! (quiet, capture-rich, three or four captures per side, either side to move):
//!
//! * `solve` and `solve_zone` with `light` on and off return the same line, node count, zones and `last_ct`, in
//!   every capture-threat / capture-opens mode, with solvers kept across calls (so their failure tables agree too);
//! * after each call the position equals its state before (the stone list as a set: an undone capture reorders
//!   it, in the full path as well), passes `check_counters`, and the light and full paths leave byte-identical
//!   positions;
//! * `line_fresh` equals the incremental `line` everywhere, also after light moves (against a full-made copy);
//! * `five_cells` equals the old full scan (a copy below), output order included.
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::*;

/// The old `five_cells`: every window in order, the first empty cell of each window holding four of p and none
/// of the other colour, deduplicated against what this call added.
fn five_cells_ref(pos: &Position, p: u8, out: &mut Vec<u16>) {
    if pos.kc[p as usize][4] == 0 {
        return;
    }
    let t = tables();
    let start = out.len();
    let (mine, theirs) = (&pos.cnt[p as usize], &pos.cnt[3 - p as usize]);
    for w in 0..NWIN {
        if mine[w] == 4 && theirs[w] == 0 {
            for &c in &t.win_cells[w] {
                if pos.board[c as usize] == EMPTY {
                    if !out[start..].contains(&c) {
                        out.push(c);
                    }
                    break;
                }
            }
        }
    }
}

/// Empty cells near the stones (within `r`), inside a box around the centre.
fn near_cells(p: &Position, r: usize, box_r: i32) -> Vec<usize> {
    let mut v: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[r - 1][c] > 0 && cheb(c, CENTER) <= box_r).collect();
    if v.is_empty() {
        v = p.legal_moves();
    }
    v
}

/// A random game: `pre` captures set up first (Player 1's on the right edge, Player 2's in the corners, so they
/// stay away from the play), then up to `plies` moves near the stones. With probability `pcap` a move takes a
/// capture when there is one, with `pthreat` it makes a four or threatens a capture, with `pbest` it is the best
/// cell by `move_score` (tactical shapes); otherwise a random nearby cell. Stops at a win.
fn random_game(rng: &mut Rng, pre: (usize, usize), plies: usize, pcap: f64, pthreat: f64, pbest: f64, box_r: i32) -> Position {
    let (c1, c2) = pre;
    let mut p = Position::new(false);
    let corners = [(0usize, 0usize), (12, 0), (0, 18), (12, 18)];
    let edges = [(18usize, 3usize), (18, 8), (18, 13), (0, 8)];
    let both = c1.min(c2);
    // Player 1 to move before and after each of these blocks
    for i in 0..both {
        // Player 1 takes the vertical pair (px, py+1..py+2), Player 2 the horizontal pair (qx+1..qx+2, qy)
        let ((px, py), (qx, qy)) = (edges[i], corners[i]);
        for c in [idx(px, py), idx(px, py + 1), idx(qx + 1, qy), idx(px, py + 2), idx(px, py + 3), idx(qx, qy), idx(qx + 2, qy), idx(qx + 3, qy)] {
            p.make(c);
        }
    }
    for &(qx, qy) in &corners[both..c2] {
        for c in [idx(qx + 1, qy), idx(qx, qy), idx(qx + 2, qy), idx(qx + 3, qy)] {
            p.make(c);
        }
    }
    if c1 > both {
        // a far filler hands the move to Player 2; Player 2 to move before and after each block
        p.make(idx(6, 18));
        for &(px, py) in &edges[both..c1] {
            for c in [idx(px, py + 1), idx(px, py), idx(px, py + 2), idx(px, py + 3)] {
                p.make(c);
            }
        }
    }
    assert_eq!((p.captures[1] as usize, p.captures[2] as usize), (c1, c2), "setup captures");
    assert_eq!(p.winner, 0);
    p.make(CENTER);
    let start = p.move_count;
    while p.winner == 0 && p.move_count < start + plies {
        let me = p.to_move;
        let x = rng.f64();
        let mut pick = None;
        if x < pcap {
            let mut v = Vec::new();
            p.capture_moves(me, &mut v);
            if !v.is_empty() {
                pick = Some(v[rng.below(v.len())] as usize);
            }
        } else if x < pcap + pthreat {
            let mut v = Vec::new();
            four_moves(&p, me, &mut v);
            capture_threat_moves(&p, me, &mut v);
            v.retain(|&c| p.is_legal(c as usize));
            if !v.is_empty() {
                pick = Some(v[rng.below(v.len())] as usize);
            }
        } else if x < pcap + pthreat + pbest {
            let v = near_cells(&p, 2, box_r);
            pick = v.iter().copied().max_by(|&a, &b| pente_core::eval::move_score(&p, a, me).partial_cmp(&pente_core::eval::move_score(&p, b, me)).unwrap().then(b.cmp(&a)));
        }
        let m = pick.unwrap_or_else(|| {
            let v = near_cells(&p, 1, box_r);
            v[rng.below(v.len())]
        });
        p.make(m);
    }
    p
}

/// A position with many fours: up to `n` stones dropped at random into a small box, colours alternating, legality
/// and wins ignored (only the counters matter here).
fn dense_position(rng: &mut Rng, n: usize, r: usize) -> Position {
    let mut p = Position::new(false);
    let lo = MID - r;
    for _ in 0..n {
        let c = idx(lo + rng.below(2 * r + 1), lo + rng.below(2 * r + 1));
        if p.board[c] == EMPTY {
            p.make(c);
        }
    }
    p
}

struct Case {
    pos: Position,
    what: String,
}

/// The random positions: 2,400 in release builds (300 in debug builds, which also run the make/undo pairing
/// assertions).
fn positions() -> Vec<Case> {
    let n = if cfg!(debug_assertions) { 300 } else { 2400 };
    let mut rng = Rng(0x5eed_1a67_0000_0001);
    let pre = [(0, 0), (0, 0), (0, 1), (1, 0), (2, 2), (3, 3), (3, 4), (4, 3), (4, 4), (0, 4), (4, 0), (3, 2)];
    let mut out = Vec::with_capacity(n);
    while out.len() < n {
        let i = out.len();
        let pre_i = pre[i % pre.len()];
        let plies = 10 + rng.below(51);
        // a mix: quiet random games, capture-rich ones, tactical (best-move) ones
        let (pcap, pthreat, pbest) = match i % 4 {
            0 => (0.0, 0.0, 0.0),
            1 => (0.7, 0.1, 0.1),
            2 => (0.2, 0.3, 0.3),
            _ => (0.4, 0.2, 0.2),
        };
        let box_r = 4 + (i % 4) as i32;
        let mut pos = random_game(&mut rng, pre_i, plies, pcap, pthreat, pbest, box_r);
        if pos.winner != 0 {
            pos.undo();
        }
        assert_eq!(pos.winner, 0);
        // three in four: back up to a position that needs a search (no win at once for either side, no four of
        // the side not to move), keeping at least 10 moves of play from the centre on
        if i % 4 != 3 {
            let floor = pos.move_count - pos.moves().iter().rev().take_while(|&&c| c != CENTER).count();
            while pos.move_count > floor + 10 {
                let (me, op) = (pos.to_move, 3 - pos.to_move);
                if pos.winning_move(me).is_none() && pos.winning_move(op).is_none() && pos.n4(op) == 0 {
                    break;
                }
                pos.undo();
            }
        }
        let mut what = format!("#{i} caps {:?} moves {}", pos.captures, pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "));
        // either side to move: every other position hands the move to the other side
        if i % 2 == 1 {
            flip_side(&mut pos);
            what.push_str(" (side flipped)");
        }
        out.push(Case { pos, what });
    }
    out
}

/// Solvers kept across calls (as the provers keep theirs): one per mode and path.
struct Pair {
    light: Vcf,
    full: Vcf,
    ct: bool,
    opens: bool,
}

fn check_call(pair: &mut Pair, case: &Case, zone: bool, limit: u64, depth: i32, stats: &mut [u64; 7]) {
    let what = &case.what;
    let mode = format!("ct {} opens {} zone {zone} limit {limit} depth {depth}", pair.ct, pair.opens);
    let mut pl = case.pos.clone();
    let mut pf = case.pos.clone();
    pair.light.limit = limit;
    pair.full.limit = limit;
    let rl = if zone { pair.light.solve_zone(&mut pl, depth) } else { pair.light.solve(&mut pl, depth) };
    let rf = if zone { pair.full.solve_zone(&mut pf, depth) } else { pair.full.solve(&mut pf, depth) };
    assert_eq!(rl, rf, "line differs: {mode}: {what}");
    assert_eq!(pair.light.nodes, pair.full.nodes, "nodes differ: {mode}: {what}");
    assert_eq!(pair.light.last_ct, pair.full.last_ct, "last_ct differs: {mode}: {what}");
    if zone {
        assert_eq!(pair.light.zone(), pair.full.zone(), "zone differs: {mode}: {what}");
        assert_eq!(pair.light.zone_att, pair.full.zone_att, "zone_att differs: {mode}: {what}");
        assert_eq!(pair.light.zone_def, pair.full.zone_def, "zone_def differs: {mode}: {what}");
    }
    // the positions: back to their state before, and byte-identical between the two paths
    if let Some(f) = pl.state_diff(&case.pos, false) {
        panic!("light path changed the position ({f}): {mode}: {what}");
    }
    if let Some(f) = pf.state_diff(&case.pos, false) {
        panic!("full path changed the position ({f}): {mode}: {what}");
    }
    if let Some(f) = pl.state_diff(&pf, true) {
        panic!("light and full paths leave different positions ({f}): {mode}: {what}");
    }
    pl.check_counters().unwrap_or_else(|e| panic!("{e}: {mode}: {what}"));
    stats[0] += 1;
    stats[1] += pair.light.nodes;
    if let Some(l) = &rl {
        stats[2] += 1;
        if pair.light.last_ct > 0 {
            stats[3] += 1;
        }
        if l.len() >= 5 {
            stats[4] += 1;
        }
    }
    if pair.light.nodes >= 100 {
        stats[5] += 1;
    }
    if pair.light.nodes > limit {
        stats[6] += 1;
    }
}

#[test]
fn light_vcf_is_the_same_search() {
    let cases = positions();
    let mut pairs: Vec<Pair> = Vec::new();
    for ct in [true, false] {
        for opens in [false, true] {
            let mk = |light: bool| Vcf::with_bits(20_000, 14).with_capture_threats(ct).with_capture_opens(opens).with_light(light);
            pairs.push(Pair { light: mk(true), full: mk(false), ct, opens });
        }
    }
    assert!(pairs[0].light.light && !pairs[0].full.light);
    assert!(Vcf::new(10).light, "light is the default");
    let mut stats = [0u64; 7];
    let mut rng = Rng(77);
    for case in &cases {
        for pair in pairs.iter_mut() {
            // mostly the provers' budgets; sometimes a small one, so searches stop at the limit too
            let limit = match rng.below(4) {
                0 => 200,
                1 => 3_000,
                _ => 20_000,
            };
            let depth = if rng.below(3) == 0 { 6 } else { 10 };
            check_call(pair, case, false, limit, depth, &mut stats);
            check_call(pair, case, true, limit, depth, &mut stats);
        }
    }
    eprintln!(
        "{} positions, {} call pairs, {} nodes; {} wins ({} using capture threats, {} of 3+ attacker moves); {} calls of 100+ nodes, {} at the limit",
        cases.len(),
        stats[0],
        stats[1],
        stats[2],
        stats[3],
        stats[4],
        stats[5],
        stats[6]
    );
    // the positions must exercise the solver: wins, and wins that need capture threats
    assert!(stats[2] > cases.len() as u64 / 4, "too few wins: {stats:?}");
    assert!(stats[3] > 20, "too few capture-threat wins: {stats:?}");
}

/// (`noline`: the full make keeps no `line` scores, so there is nothing to compare)
#[cfg(not(feature = "noline"))]
#[test]
fn line_fresh_matches_line() {
    let cases = positions();
    let mut rng = Rng(5);
    for case in &cases {
        let p = &case.pos;
        for pl in 1..=2u8 {
            for c in 0..SIZE {
                assert_eq!(p.line_fresh(pl, c), p.line[pl as usize][c], "{} at {c}: {}", pl, case.what);
            }
        }
        // after some light moves (captures included), against a copy kept by full moves
        let (mut a, mut b) = (p.clone(), p.clone());
        let k = 1 + rng.below(6);
        let mut made = 0;
        for _ in 0..k {
            if a.winner != 0 {
                break;
            }
            let me = a.to_move;
            let mut v = Vec::new();
            a.capture_moves(me, &mut v);
            if v.is_empty() || rng.below(2) == 0 {
                v = near_cells(&a, 2, 9).into_iter().map(|c| c as u16).collect();
            }
            let m = v[rng.below(v.len())] as usize;
            a.make_light(m);
            b.make(m);
            made += 1;
        }
        for pl in 1..=2u8 {
            for c in 0..SIZE {
                assert_eq!(a.line_fresh(pl, c), b.line[pl as usize][c], "after light moves: {}", case.what);
            }
        }
        b.check_counters().unwrap();
        for _ in 0..made {
            a.undo_light();
        }
        if let Some(f) = a.state_diff(p, false) {
            panic!("light moves not undone ({f}): {}", case.what);
        }
        a.check_counters().unwrap();
    }
}

#[test]
fn five_cells_matches_the_full_scan() {
    let cases = positions();
    let mut rng = Rng(99);
    let mut several = 0;
    let check = |p: &Position, what: &str, several: &mut usize| {
        for pl in 1..=2u8 {
            // with and without cells already in `out` (the dedup only looks at what this call added)
            for prefix in [vec![], vec![7u16, 300], vec![p.stones[0]]] {
                let (mut a, mut b) = (prefix.clone(), prefix.clone());
                p.five_cells(pl, &mut a);
                five_cells_ref(p, pl, &mut b);
                assert_eq!(a, b, "player {pl}: {what}");
            }
            if p.kc[pl as usize][4] >= 3 {
                *several += 1;
            }
        }
    };
    for case in &cases {
        check(&case.pos, &case.what, &mut several);
    }
    for i in 0..3000 {
        let r = 2 + rng.below(5);
        let n = 20 + rng.below(120);
        let p = dense_position(&mut rng, n, r);
        check(&p, &format!("dense #{i} ({n} drops, box {r})"), &mut several);
    }
    assert!(several > 500, "too few positions with several fours: {several}");
}

/// Every window, both players, every gap: four stones of one colour in one window, alone and with a second four
/// in a random window (several fours, so the scan's early stop is tried across chunks). The random positions
/// above stay near the centre and never put a four in the last, 28-window chunk (horizontal windows on the rows
/// y = 17 and 18), which `five_cells` masks separately; this reaches every chunk.
#[test]
fn five_cells_every_window() {
    let t = tables();
    // only stones of p, each followed by a side flip (no captures, no other colour)
    let build = |p: u8, cells: &[u16]| -> Position {
        let mut pos = Position::new(false);
        if p == 2 {
            flip_side(&mut pos);
        }
        for &c in cells {
            if pos.board[c as usize] == EMPTY {
                pos.make(c as usize);
                flip_side(&mut pos);
            }
        }
        pos.check_counters().unwrap();
        pos
    };
    let check = |pos: &Position, what: &str| {
        for pl in 1..=2u8 {
            for prefix in [vec![], vec![7u16, 300]] {
                let (mut a, mut b) = (prefix.clone(), prefix.clone());
                pos.five_cells(pl, &mut a);
                five_cells_ref(pos, pl, &mut b);
                assert_eq!(a, b, "player {pl}: {what}");
            }
        }
    };
    let mut rng = Rng(0xf17e);
    let (mut tail, mut several) = (0, 0);
    for w in 0..NWIN {
        for gap in 0..5 {
            let four: Vec<u16> = (0..5).filter(|&k| k != gap).map(|k| t.win_cells[w][k]).collect();
            for p in 1..=2u8 {
                let pos = build(p, &four);
                let mut v = Vec::new();
                pos.five_cells(p, &mut v);
                // the gap, and the end cell of a shifted window when the four stones are consecutive
                assert!(v.contains(&t.win_cells[w][gap]) && !v.is_empty() && v.len() <= 2, "window {w} gap {gap} player {p}: {v:?}");
                check(&pos, &format!("window {w} gap {gap} player {p}"));
                if w >= NWIN / 32 * 32 {
                    tail += 1;
                }
                let (w2, g2) = (rng.below(NWIN), rng.below(5));
                let mut cells = four.clone();
                cells.extend((0..5).filter(|&k| k != g2).map(|k| t.win_cells[w2][k]));
                let pos = build(p, &cells);
                if pos.kc[p as usize][4] >= 2 {
                    several += 1;
                }
                check(&pos, &format!("windows {w} gap {gap} and {w2} gap {g2}, player {p}"));
            }
        }
    }
    assert_eq!(tail, (NWIN % 32) * 10);
    assert!(several > 5000, "too few positions with several fours: {several}");
}
