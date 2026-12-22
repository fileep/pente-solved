//! The relevance zone of a continuous-four (VCF) win against every defender move outside it.
//!
//! At a quiet defender node df-pn (dfpn.rs) and the tree prover (prove.rs) let the defender pass; when the attacker
//! then wins by VCF, the defender is given only the cells that VCF depended on (`Vcf::zone`) plus the global
//! counters (`global_counters`). Every other defender move is assumed to lose, so it must leave the attacker a
//! VCF. These tests brute-force that claim: every legal defender move outside zone and counters is played and an
//! unrestricted VCF search (large budget, fresh failure table) must still find a win.
//!
//! Before 2026-11-29 the zone missed the flanks of attacker pairs formed or exposed during the line, and lines of
//! defender stones cleared by a defender capture: the long fuzz below found holes at 205 of its 3,100 nodes (and
//! 3 of the 60 in the quick one), and the reviewer's shape below was one.
//!
//! The solver counts capture threats as forcing (`Vcf::capture_threats`, the default) when the attacker is one
//! capture from a capture win; the fuzz below with Player 2 at four captures also counts the nodes whose VCF
//! uses one, and `capture_threat_vcfs_leave_no_hole` checks only such nodes (`tests/capture_threats.rs` checks
//! the wins themselves against full-width defence).
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::*;

/// The defender's moves at a quiet node exactly as df-pn's strict mode builds them (dfpn.rs gen_moves_inner):
/// the zone of the attacker's VCF after a defender pass, plus the global counters. None: no VCF after the pass.
fn defender_set(pos: &Position, vcf_depth: i32, probe: u64) -> Option<Vec<u16>> {
    defender_set_ct(pos, vcf_depth, probe, false).map(|x| x.0)
}

/// As `defender_set` (with `capture_opens` as given), with the number of attacker moves of that VCF's proof tree
/// that are not fours (capture threats, captures).
fn defender_set_ct(pos: &Position, vcf_depth: i32, probe: u64, opens: bool) -> Option<(Vec<u16>, u32)> {
    let mut p = pos.clone();
    flip_side(&mut p);
    let mut v = Vcf::with_bits(probe, 16).with_capture_opens(opens);
    v.solve_zone(&mut p, vcf_depth)?;
    let mut z = v.zone().clone();
    global_counters(pos, pos.to_move, &mut z);
    z.sort_unstable();
    z.dedup();
    z.retain(|&c| pos.board[c as usize] == EMPTY && pos.is_legal(c as usize));
    Some((z, v.last_ct))
}

/// Whether the attacker (to move in `q`) has a VCF; None when the search ran out of budget. The widest sound
/// search (`capture_opens` too): any win it finds shows the move does not refute.
fn has_vcf(q: &mut Position, depth: i32) -> Option<bool> {
    let mut v = Vcf::with_bits(400_000, 18).with_capture_opens(true);
    let r = v.solve(q, depth);
    if r.is_some() {
        Some(true)
    } else if v.nodes > v.limit {
        None
    } else {
        Some(false)
    }
}

/// Defender moves outside `set` after which the attacker has no VCF any more (or the defender has won): holes in
/// the zone. Moves whose check ran out of budget are not counted.
fn holes(pos: &Position, set: &[u16], depth: i32) -> Vec<usize> {
    let mut out = Vec::new();
    for c in pos.legal_moves() {
        if set.contains(&(c as u16)) {
            continue;
        }
        let mut q = pos.clone();
        q.make(c);
        if q.winner != 0 || has_vcf(&mut q, depth) == Some(false) {
            out.push(c);
        }
    }
    out
}

fn names(v: &[usize]) -> Vec<String> {
    v.iter().map(|&c| cell_name(c)).collect()
}

/// A position from attacker stones `att` and defender stones `def` (Player 1 attacks and moved last, so the
/// defender is to move; `att.len() == def.len() + 1`), after `caps` captures by the defender in the corners.
fn build(att: &[(usize, usize)], def: &[(usize, usize)], caps: usize) -> Position {
    assert_eq!(att.len(), def.len() + 1);
    let mut p = Position::new(false);
    for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
        // attacker, defender anchor, attacker, defender captures the pair
        for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
            p.make(c);
        }
    }
    assert_eq!(p.captures[2] as usize, caps);
    for (i, &(x, y)) in att.iter().enumerate() {
        p.make(idx(x, y));
        if let Some(&(x, y)) = def.get(i) {
            p.make(idx(x, y));
        }
    }
    assert_eq!(p.to_move, 2);
    p.check_counters().unwrap();
    p
}

/// The reviewer's shape: the attacker's only VCF is the double four at (8,5) (rows of (5..7,5) and (8,6..8), each
/// closed at one end), and (8,5) forms a diagonal pair with (7,4), a direction neither four uses. A defender stone
/// on that pair's flank (6,3) lets the defender answer (8,5) by capturing (8,5)+(7,4) from (9,6), which breaks
/// both fours; with four captures already it is the defender's fifth capture and wins at once (without it the
/// attacker would simply play (8,5) again). The pair does not exist before the VCF, so neither the five-windows of
/// the line nor the counters (flanks of existing pairs) held (6,3) or (9,6). Coordinates are (column, row from the
/// top), as `idx`.
fn reviewer_position() -> Position {
    let att = [(5, 5), (6, 5), (7, 5), (8, 6), (8, 7), (8, 8), (7, 4)];
    let def = [(4, 5), (8, 9), (18, 4), (18, 10), (16, 15), (10, 15)];
    build(&att, &def, 4)
}

#[test]
fn flank_of_a_pair_formed_by_the_vcf_is_in_the_zone() {
    let pos = reviewer_position();
    let (m, a, x, cap) = (idx(8, 5), idx(7, 4), idx(6, 3), idx(9, 6));
    // the defender has no win at once, and the attacker has no four: a quiet defender node
    assert!(pos.winning_move(2).is_none() && pos.n4(1) == 0);
    // after a pass the attacker wins by continuous fours, and that win needs (8,5)
    let set = defender_set(&pos, 10, 20_000).expect("the attacker wins by VCF after a pass");
    let mut p = pos.clone();
    flip_side(&mut p);
    let line = Vcf::new(100_000).solve(&mut p, 10).unwrap();
    assert_eq!(line[0], m, "VCF {:?}", names(&line));
    // the hole: after the defender's (6,3) the attacker has no VCF at all (an unrestricted search), because every
    // VCF starts with (8,5) and the defender then captures (8,5)+(7,4) from (9,6) for its fifth capture
    let mut q = pos.clone();
    q.make(x);
    assert_eq!(q.winner, 0);
    assert_eq!(has_vcf(&mut q, 12), Some(false));
    q.make(m);
    assert_eq!(q.winning_move(2), Some(cap));
    q.make(cap);
    assert!(q.winner == 2 && q.board[m] == EMPTY && q.board[a] == EMPTY);
    // by symmetry the other flank is a hole as well
    let mut q = pos.clone();
    q.make(cap);
    assert_eq!(has_vcf(&mut q, 12), Some(false));
    // so both flanks of the pair (8,5)+(7,4) must be in the defender's move list
    assert!(set.contains(&(x as u16)) && set.contains(&(cap as u16)), "defender set {:?}", names(&set.iter().map(|&c| c as usize).collect::<Vec<_>>()));
    // and nothing else outside it refutes the VCF
    let h = holes(&pos, &set, 10);
    assert!(h.is_empty(), "defender moves outside zone and counters that refute the VCF: {:?}", names(&h));
}

/// The same through df-pn's own move generation: with zones the defender's list holds both flanks; with `no_zone`
/// it holds every legal move.
#[test]
fn dfpn_defender_moves_hold_the_flanks() {
    use pente_core::dfpn::{Dfpn, Table};
    use pente_core::prove::ProveOpts;
    let pos = reviewer_position();
    let tt = Table::with_bytes(1 << 22);
    let mut d = Dfpn::new(&tt, 1, ProveOpts { probe_nodes: 5000, ..Default::default() });
    let rs = d.root_replies(&mut pos.clone());
    assert!(rs.contains(&(idx(6, 3) as u16)) && rs.contains(&(idx(9, 6) as u16)));
    assert!(rs.len() < 60, "{} replies", rs.len());
    let mut d = Dfpn::new(&tt, 1, ProveOpts { probe_nodes: 5000, no_zone: true, ..Default::default() });
    let rs = d.root_replies(&mut pos.clone());
    assert_eq!(rs.len(), pos.legal_moves().len());
}

/// Random local games (as in tests/vct.rs), after `caps` captures by Player 2 in the corners (capture wins
/// close): at every quiet defender node where the attacker wins by VCF after a pass, every legal defender move
/// outside zone and counters must leave the attacker a VCF. With `ct_only`, only nodes whose VCF uses a capture
/// threat (or a capture that leaves a threat) count; `opens`: zones of `capture_opens` searches. Returns (nodes,
/// moves checked, failures, nodes whose VCF used capture threats).
fn fuzz_ct(seed: u64, want: usize, caps: usize, ct_only: bool, opens: bool) -> (usize, usize, Vec<String>, usize) {
    let mut rng = Rng(seed);
    let (mut nodes, mut tried, mut ct_nodes) = (0, 0, 0);
    let mut bad: Vec<String> = Vec::new();
    for g in 0..want * if ct_only { 300 } else { 60 } {
        if nodes >= want {
            break;
        }
        let mut p = Position::new(false);
        for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
            for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
                p.make(c);
            }
        }
        let start = p.move_count;
        while p.winner == 0 && p.move_count < start + 16 + (g % 20) {
            let mut near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[0][c] > 0 && cheb(c, CENTER) <= 7).collect();
            if near.is_empty() {
                near.push(CENTER);
            }
            p.make(near[rng.below(near.len())]);
        }
        let (def, att) = (p.to_move, 3 - p.to_move);
        if p.winner != 0 || p.winning_move(def).is_some() || p.n4(att) > 0 {
            continue;
        }
        let Some((set, ct)) = defender_set_ct(&p, 10, 20_000, opens) else { continue };
        if ct_only && ct == 0 {
            continue;
        }
        nodes += 1;
        ct_nodes += (ct > 0) as usize;
        tried += p.legal_moves().len() - set.len();
        let h = holes(&p, &set, 10);
        if !h.is_empty() {
            bad.push(format!("game {g} {:?}: {:?}", names(&p.moves()), names(&h)));
        }
    }
    (nodes, tried, bad, ct_nodes)
}

fn run_fuzz(seed: u64, want: usize, caps: usize) -> Vec<String> {
    run_fuzz_ct(seed, want, caps, false, false)
}

fn run_fuzz_ct(seed: u64, want: usize, caps: usize, ct_only: bool, opens: bool) -> Vec<String> {
    let (nodes, tried, bad, ct) = fuzz_ct(seed, want, caps, ct_only, opens);
    println!("seed {seed}, {caps} captures by Player 2{}{}: {nodes} quiet defender nodes with a VCF after a pass ({ct} with capture threats); {tried} defender moves outside zone and counters checked; {} nodes with holes", if ct_only { ", capture-threat VCFs only" } else { "" }, if opens { ", capture_opens" } else { "" }, bad.len());
    assert!(nodes >= want / 2);
    bad
}

fn check(bad: Vec<String>) {
    assert!(bad.is_empty(), "{} positions with holes: {}", bad.len(), bad.join("; "));
}

#[test]
fn no_defender_move_outside_the_zone_refutes_the_vcf() {
    check(run_fuzz(77, 60, 0));
}

/// The same with Player 2 one capture from a capture win, so every capture it can make counts.
#[test]
fn no_defender_move_outside_the_zone_refutes_the_vcf_near_capture_win() {
    check(run_fuzz(78, 40, 4));
}

/// Only nodes whose VCF after the pass uses a capture threat: the attacker is Player 2 with four captures
/// (or three, then a capture that leaves a capture threat).
#[test]
fn capture_threat_vcfs_leave_no_hole() {
    check(run_fuzz_ct(79, 24, 4, true, false));
}

/// The same for `capture_opens` zones (captures that open a four at any capture count), after two captures.
#[test]
fn capture_opening_vcfs_leave_no_hole() {
    check(run_fuzz_ct(80, 16, 2, true, true));
}

#[test]
#[ignore] // a few minutes: cargo test --release --test zone_capture -- --ignored --nocapture
fn zone_fuzz_long() {
    let mut bad = Vec::new();
    for (seed, caps) in [(1, 0), (2, 3), (3, 4), (4, 0), (5, 2)] {
        bad.extend(run_fuzz(seed, 600, caps));
    }
    for (seed, caps) in [(6, 4), (7, 3), (8, 4)] {
        bad.extend(run_fuzz_ct(seed, 150, caps, true, false));
    }
    check(bad);
}

/// `capture_opens` zones (captures that open a four at any capture count), capture-threat VCFs only.
#[test]
#[ignore] // 10 to 20 minutes a seed: cargo test --release --test zone_capture opens -- --ignored --nocapture
fn zone_fuzz_long_opens() {
    // PENTE_FUZZ_SEEDS=10,11 runs only those seeds
    let only: Option<Vec<u64>> = std::env::var("PENTE_FUZZ_SEEDS").ok().map(|s| s.split(',').filter_map(|x| x.trim().parse().ok()).collect());
    let mut bad = Vec::new();
    for (seed, caps) in [(9, 0), (10, 2), (11, 3)] {
        if only.as_ref().is_some_and(|o| !o.contains(&seed)) {
            continue;
        }
        bad.extend(run_fuzz_ct(seed, 100, caps, true, true));
    }
    check(bad);
}
