//! B14 (`ProveOpts::b14`): at a zone node df-pn searches for more continuous-four wins after the defender's pass,
//! each with the attacker kept off the cells of the list so far, and gives the defender only the intersection of
//! the wins' zones plus the global counters. Every defender move outside that list must still leave the attacker a
//! continuous-four win (some win's zone misses it). These tests brute-force the claim as tests/zone_capture.rs does
//! for one zone: every legal defender move outside df-pn's own list is played and an unrestricted VCF search
//! (large budget, fresh failure table, `capture_opens` on: the widest sound search) must still find a win.
use pente_core::board::*;
use pente_core::dfpn::{Dfpn, Table};
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::threat::*;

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

fn names(v: &[usize]) -> Vec<String> {
    v.iter().map(|&c| cell_name(c)).collect()
}

/// Random local games (as tests/zone_capture.rs), after `caps` captures by Player 2 in the corners: at quiet
/// defender nodes with a VCF after a pass, df-pn's list with `--b14 k` against every legal move outside it.
/// Returns (nodes, nodes whose list B14 narrowed, nodes left with no reply, moves checked, failures).
fn fuzz(seed: u64, want: usize, caps: usize, k: u8) -> (usize, usize, usize, usize, Vec<String>) {
    let mut rng = Rng(seed);
    let (mut nodes, mut narrowed, mut empty, mut tried) = (0, 0, 0, 0);
    let mut bad = Vec::new();
    let tt = Table::with_bytes(1 << 22);
    for g in 0..want * 60 {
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
        // a quiet defender node (no win at once, no attacker four, no capture-win threat), no symmetry (the list
        // holds one move per class of a symmetric position)
        if p.winner != 0 || p.winning_move(def).is_some() || p.n4(att) > 0 || p.stabilizer().len() > 1 {
            continue;
        }
        if p.captures[att as usize] >= 4 && p.find_capture(att).is_some() {
            continue;
        }
        let mut q = p.clone();
        flip_side(&mut q);
        if Vcf::with_bits(20_000, 16).solve(&mut q, 10).is_none() {
            continue;
        }
        let o = |b14: u8| ProveOpts { probe_nodes: 20_000, b14, ..Default::default() };
        let one = Dfpn::new(&tt, att, o(0)).root_replies(&mut p.clone());
        let set = Dfpn::new(&tt, att, o(k)).root_replies(&mut p.clone());
        assert!(set.iter().all(|c| one.contains(c)), "game {g}: the B14 list is not inside the one-zone list");
        nodes += 1;
        narrowed += (set.len() < one.len()) as usize;
        empty += set.is_empty() as usize;
        let mut holes = Vec::new();
        for c in p.legal_moves() {
            if set.contains(&(c as u16)) {
                continue;
            }
            tried += 1;
            let mut r = p.clone();
            r.make(c);
            if r.winner != 0 || has_vcf(&mut r, 10) == Some(false) {
                holes.push(c);
            }
        }
        if !holes.is_empty() {
            bad.push(format!("game {g} {:?}: {:?}", names(&p.moves()), names(&holes)));
        }
    }
    (nodes, narrowed, empty, tried, bad)
}

fn run(seed: u64, want: usize, caps: usize, k: u8) {
    let (nodes, narrowed, empty, tried, bad) = fuzz(seed, want, caps, k);
    println!("seed {seed}, {caps} captures by Player 2, --b14 {k}: {nodes} zone nodes, {narrowed} narrowed, {empty} with no reply left; {tried} defender moves outside the list checked; {} nodes with holes", bad.len());
    assert!(nodes >= want / 2);
    assert!(bad.is_empty(), "{} positions with holes: {}", bad.len(), bad.join("; "));
}

#[test]
fn no_defender_move_outside_the_b14_list_refutes_every_win() {
    run(77, 40, 0, 3);
}

#[test]
fn no_defender_move_outside_the_b14_list_refutes_every_win_near_capture_win() {
    run(78, 30, 4, 3);
}

#[test]
#[ignore] // a few minutes: cargo test --release --features bitboard --test b14 -- --ignored --nocapture
fn b14_fuzz_long() {
    for (seed, caps, k) in [(1, 0, 1), (2, 3, 2), (3, 4, 3), (4, 0, 3), (5, 2, 3)] {
        run(seed, 300, caps, k);
    }
}

/// Diagnostics (not a check): the dfpn-tree root job of a screen position with and without B14, its df-pn
/// counters side by side. PENTE_B14_ROOT (default j10-J9), PENTE_B14_K (default 1), PENTE_B14_CALLS (200000).
#[test]
#[ignore] // cargo test --release --features bitboard --test b14 diag -- --ignored --nocapture
fn diag_root_job() {
    let root = std::env::var("PENTE_B14_ROOT").unwrap_or("K10 J11 H10 J9 J10".to_string());
    let k: u8 = std::env::var("PENTE_B14_K").ok().and_then(|v| v.parse().ok()).unwrap_or(1);
    let calls: u64 = std::env::var("PENTE_B14_CALLS").ok().and_then(|v| v.parse().ok()).unwrap_or(200_000);
    let moves: Vec<usize> = root.split(' ').map(|x| parse_cell(x).unwrap()).collect();
    // PENTE_B14_ONLY=K: that setting alone (timings: a second search in the same process runs slower)
    let only: Option<u8> = std::env::var("PENTE_B14_ONLY").ok().and_then(|v| v.parse().ok());
    for b14 in only.map_or(vec![0, k], |o| vec![o]) {
        let tt = Table::with_bytes(3 << 29);
        let mut o = pente_core::ptree::TreeOpts::default().job;
        o.b14 = b14;
        let mut d = Dfpn::new(&tt, 1, o);
        d.limit = calls;
        let mut p = Position::from_moves(&moves, false).unwrap();
        let t0 = std::time::Instant::now();
        let r = d.solve(&mut p);
        println!("--b14 {b14}: {r:?} in {:.1} s\n{:?}", t0.elapsed().as_secs_f64(), d.stats);
    }
    println!("{}", pente_core::dfpn::b14_report());
}
