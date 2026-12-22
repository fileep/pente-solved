//! Wide-node bookkeeping (`ProveOpts::wide_node`, docs/lab/widenode.md): with every fix on, df-pn must agree with
//! the default search wherever both decide (a proof one way and a disproof the other would show a bug), and a proof
//! found with the fixes must hold up for every reply to its first move under the default search.
//!
//! cargo test --release --test widenode -- --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::prove::*;

/// The quiet bench's settings (`dfpn-bench2 --width 10 --widen 5 --hidden-cands 8`).
fn opts(wide_node: u8) -> ProveOpts {
    ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, wide_node, ..Default::default() }
}

/// Quiet bench positions (0-based lines of data/bench2.txt) the default search proves in a few thousand MID calls.
const CHEAP: [usize; 6] = [10, 11, 12, 23, 25, 26];

fn positions() -> Vec<Position> {
    let Ok(text) = std::fs::read_to_string("../data/bench2.txt") else { return Vec::new() };
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    CHEAP
        .iter()
        .filter_map(|&i| lines.get(i))
        .filter_map(|l| Position::from_moves(&l.split(' ').filter_map(parse_cell).collect::<Vec<_>>(), false).ok())
        .collect()
}

fn solve(p: &Position, wide_node: u8, limit: u64) -> (Option<bool>, DfpnStats, Option<usize>) {
    let tt = Table::with_bytes(64 << 20);
    let mut q = p.clone();
    let mut d = Dfpn::new(&tt, q.to_move, opts(wide_node));
    d.limit = limit;
    let r = d.solve(&mut q);
    let first = if r == Some(true) { d.main_line(&q, 1).first().copied() } else { None };
    (r, d.stats.clone(), first)
}

#[test]
fn every_fix_agrees_with_the_default_search() {
    let ps = positions();
    if ps.is_empty() {
        return;
    }
    let mut proven = [0, 0];
    for (i, p) in ps.iter().enumerate() {
        let (r0, s0, _) = solve(p, 0, 40_000);
        for wn in [WN_ROTATE, WN_OUTSIDE, WN_LAZY, WN_CACHE, WN_LIGHT, WN_DEFER, WN_FILTER, WN_LAZY | WN_REM1, 63, 255] {
            let (r1, s1, _) = solve(p, wn, 80_000);
            println!("position {i}, wide-node {wn}: default {r0:?} ({} MID calls), fixes {r1:?} ({} MID calls)", s0.mid_calls, s1.mid_calls);
            assert!(!(r0 == Some(true) && r1 == Some(false)) && !(r0 == Some(false) && r1 == Some(true)), "position {i}, wide-node {wn}: {r0:?} vs {r1:?}");
            if wn == 255 {
                proven[1] += (r1 == Some(true)) as usize;
            }
        }
        proven[0] += (r0 == Some(true)) as usize;
    }
    println!("proven: default {}, all fixes {}", proven[0], proven[1]);
    assert!(proven[1] > 0);
}

/// Light set-up changes nothing but the cost of the set-up: the same search, call for call.
#[test]
fn light_setup_is_the_same_search() {
    for (i, p) in positions().iter().enumerate() {
        let (r0, s0, _) = solve(p, 0, 20_000);
        let (r1, s1, _) = solve(p, WN_LIGHT, 20_000);
        assert_eq!((r0, s0.mid_calls), (r1, s1.mid_calls), "position {i}");
    }
}

/// The epoch filter skips only re-reads that could not have found a child decided: the same search, call for call
/// (one thread), with fewer probes.
#[test]
fn filter_is_the_same_search() {
    for (i, p) in positions().iter().enumerate() {
        let (r0, s0, _) = solve(p, 0, 20_000);
        let (r1, s1, _) = solve(p, WN_FILTER, 20_000);
        assert_eq!((r0, s0.mid_calls), (r1, s1.mid_calls), "position {i}");
        assert_eq!(s0.wn_reread_hit, s1.wn_reread_hit, "position {i}: re-reads that found a child decided");
        assert!(s1.wn_reread <= s0.wn_reread, "position {i}");
        println!("position {i}: re-reads {} -> {} ({} skipped)", s0.wn_reread, s1.wn_reread, s1.wn_filter_skip);
    }
}

/// The child cache only skips work for children it knows are proven: on these short searches (few table
/// evictions) the same search, call for call.
#[test]
fn cache_is_the_same_search_without_evictions() {
    for (i, p) in positions().iter().enumerate() {
        let (r0, s0, _) = solve(p, 0, 20_000);
        let (r1, s1, _) = solve(p, WN_CACHE | WN_LIGHT, 20_000);
        assert_eq!((r0, s0.mid_calls), (r1, s1.mid_calls), "position {i}");
        assert!(s1.wn_cache_misses > 0 || s1.wn_wide_entries == 0, "position {i}: the cache was not used");
    }
}

/// A proof made with every fix on: each reply to its first move is proven again by the default search (its own
/// table) or is beyond that search's budget, never disproven.
#[test]
fn proofs_with_every_fix_hold_for_every_reply() {
    let ps = positions();
    let Some(p) = ps.get(1) else { return };
    let (r, _, first) = solve(p, 255, 80_000);
    assert_eq!(r, Some(true));
    let mut q = p.clone();
    q.make(first.unwrap());
    let att = 3 - q.to_move;
    let (mut ok, mut open) = (0, 0);
    let tt = Table::with_bytes(64 << 20);
    for c in q.legal_moves() {
        let mut x = q.clone();
        x.make(c);
        assert!(x.winner != 3 - att, "reply {} wins for the defender", cell_name(c));
        let mut d = Dfpn::new(&tt, att, opts(0));
        d.limit = d.stats.mid_calls + 3_000;
        match d.solve(&mut x) {
            Some(true) => ok += 1,
            Some(false) => panic!("reply {} refutes a proof made with every fix", cell_name(c)),
            None => open += 1,
        }
    }
    println!("{ok} replies proven again, {open} beyond the budget");
    assert!(ok > 0);
}
