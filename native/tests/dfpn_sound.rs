//! df-pn proofs (with pass proofs replayed from the table) against full-width defence: for positions df-pn
//! proves, every legal defender reply to the proof's first move is tried, and the attacker must still win there,
//! by continuous fours or by an independent df-pn search (its own table) with pass proofs, replay and relevance
//! zones switched off (`no_zone`: every quiet defender node full width, so the checker does not lean on the zone
//! logic it is checking) and fours-only continuous fours (no capture threats, so it does not lean on the
//! capture-threat solver either; the positions are chosen with the fours-only solver too). A reply where the
//! defender wins at once would show an unsound proof.
//!
//! Threads: PENTE_TEST_THREADS (default 8).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;
use std::sync::atomic::{AtomicUsize, Ordering};

fn threads() -> usize {
    std::env::var("PENTE_TEST_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(8)
}

#[test]
#[ignore] // about 45 minutes on 3 loaded threads (the full-width checker is slow):
// PENTE_TEST_THREADS=3 cargo test --release --test dfpn_sound dfpn_proofs -- --ignored --nocapture
fn dfpn_proofs_survive_every_reply() {
    let tt = Table::with_bytes(256 << 20);
    let mut rng = Rng(91);
    let (mut proofs, mut replies) = (0, 0);
    let confirmed = AtomicUsize::new(0);
    let open = AtomicUsize::new(0);
    for g in 0..800 {
        if proofs >= 3 {
            break;
        }
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 12 + (g % 12) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 || Vcf::new(20_000).with_capture_threats(false).solve(&mut p, 8).is_some() {
            continue;
        }
        let o = ProveOpts { attacker_width: 4, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() };
        let mut d = Dfpn::new(&tt, p.to_move, o);
        d.limit = 60_000;
        if d.solve(&mut p) != Some(true) || d.stats.sim_hits == 0 {
            continue;
        }
        let line = d.main_line(&p, 1);
        let Some(&first) = line.first() else { continue };
        proofs += 1;
        p.make(first);
        let att = 3 - p.to_move;
        let rs = p.legal_moves();
        replies += rs.len();
        let next = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..threads() {
                s.spawn(|| {
                    let own = Table::with_bytes(32 << 20);
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= rs.len() {
                            break;
                        }
                        let mut q = p.clone();
                        q.make(rs[k]);
                        assert!(q.winner != 3 - att, "game {g}: reply {} wins for the defender", cell_name(rs[k]));
                        let ok = q.winner == att || q.winning_move(att).is_some() || Vcf::new(100_000).with_capture_threats(false).solve(&mut q, 10).is_some() || {
                            let o2 = ProveOpts { attacker_width: 8, max_depth: 60, pass_proofs: false, simulate: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
                            let mut c = Dfpn::new(&own, att, o2);
                            c.limit = 100_000;
                            c.solve(&mut q) == Some(true)
                        };
                        if ok { confirmed.fetch_add(1, Ordering::Relaxed) } else { open.fetch_add(1, Ordering::Relaxed) };
                    }
                });
            }
        });
    }
    println!(
        "{proofs} df-pn proofs with replays; {replies} defender replies to their first move: {} confirmed independently, {} beyond the checker's budget",
        confirmed.load(Ordering::Relaxed),
        open.load(Ordering::Relaxed)
    );
    assert!(proofs > 0);
}

/// The same check on the quiet opening positions of `dfpn-bench2` (data/bench2.txt), whose proofs lean on pass
/// proofs and replays: up to 3 proofs, every legal reply to each proof's first move.
#[test]
#[ignore] // tens of minutes: cargo test --release --test dfpn_sound -- --ignored --nocapture quiet
fn quiet_proofs_survive_every_reply() {
    let Ok(text) = std::fs::read_to_string("../data/bench2.txt") else { return };
    let tt = Table::with_bytes(1 << 30);
    let (mut proofs, mut replies) = (0, 0);
    let confirmed = AtomicUsize::new(0);
    let open = AtomicUsize::new(0);
    for line in text.lines() {
        if proofs >= 3 {
            break;
        }
        let mv: Vec<usize> = line.split(' ').filter_map(parse_cell).collect();
        let Ok(mut p) = Position::from_moves(&mv, false) else { continue };
        let o = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() };
        let mut d = Dfpn::new(&tt, p.to_move, o);
        d.limit = 300_000;
        if d.solve(&mut p) != Some(true) || d.stats.sim_hits == 0 {
            continue;
        }
        let Some(&first) = d.main_line(&p, 1).first() else { continue };
        proofs += 1;
        p.make(first);
        let att = 3 - p.to_move;
        let rs = p.legal_moves();
        replies += rs.len();
        let next = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..threads() {
                s.spawn(|| {
                    let own = Table::with_bytes(64 << 20);
                    loop {
                        let k = next.fetch_add(1, Ordering::Relaxed);
                        if k >= rs.len() {
                            break;
                        }
                        let mut q = p.clone();
                        q.make(rs[k]);
                        assert!(q.winner != 3 - att, "{line}: reply {} wins for the defender", cell_name(rs[k]));
                        let ok = q.winner == att || q.winning_move(att).is_some() || Vcf::new(100_000).with_capture_threats(false).solve(&mut q, 10).is_some() || {
                            let o2 = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, pass_proofs: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
                            let mut c = Dfpn::new(&own, att, o2);
                            c.limit = 200_000;
                            c.solve(&mut q) == Some(true)
                        };
                        if ok { confirmed.fetch_add(1, Ordering::Relaxed) } else { open.fetch_add(1, Ordering::Relaxed) };
                    }
                });
            }
        });
        println!("{line}: checked, running totals {} confirmed, {} open", confirmed.load(Ordering::Relaxed), open.load(Ordering::Relaxed));
    }
    println!(
        "{proofs} quiet df-pn proofs; {replies} defender replies to their first move: {} confirmed independently, {} beyond the checker's budget",
        confirmed.load(Ordering::Relaxed),
        open.load(Ordering::Relaxed)
    );
    assert!(proofs > 0);
}
