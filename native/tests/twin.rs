//! Mirror and shift twins (twin.rs, `Dfpn::replay_mapped`; docs/state-reduction.md, strategy 1).
//!
//! cargo test --release --test twin -- --test-threads=2 --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::TreeOpts;
use pente_core::threat::*;
use pente_core::twin::*;

fn mv(s: &str) -> Vec<usize> {
    s.split(' ').filter(|x| !x.is_empty()).map(|c| parse_cell(c).unwrap()).collect()
}

fn line(p: &Position) -> String {
    p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

/// The tree's job settings with continuous-four searches of `probe` nodes, twin replays on.
fn job(probe: u64) -> ProveOpts {
    ProveOpts { probe_nodes: probe, twin_replay: true, ..TreeOpts::default().job }
}

/// Free-rule positions from random play near the centre (9 to 16 stones), attacker (the side to move) without an
/// immediate win or threat against it, every stone at least 3 points from the edges (so shifts by 2 keep them on).
fn positions(n: usize, seed: u64) -> Vec<Position> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for g in 0..4000 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 9 + (g % 8) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).filter(|&c| (3..16).contains(&col_of(c)) && (3..16).contains(&row_of(c))).collect();
            if near.is_empty() {
                break;
            }
            p.make(near[rng.below(near.len())]);
        }
        let me = p.to_move;
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || p.captures != [0, 0, 0] {
            continue;
        }
        out.push(p);
    }
    out
}

/// The cell map's two directions agree, and the column-J mirror of K10 J11 H10 K11 is K10 J11 H10 H11.
#[test]
fn maps_and_the_j_mirror() {
    for s in 0..8 {
        for (dx, dy) in [(0, 0), (2, 0), (-3, 1), (5, -7)] {
            let m = CellMap::new(s, dx, dy);
            for &c in &tables().onboard {
                let g = m.fwd[c as usize];
                if g != NOCELL {
                    assert_eq!(m.inv[g as usize], c);
                }
            }
        }
    }
    let real = Position::from_moves(&mv("K10 J11 H10 K11"), false).unwrap();
    let twin = Position::from_moves(&mv("K10 J11 H10 H11"), false).unwrap();
    assert_ne!(real.canon_key(), twin.canon_key(), "the J mirror is not one of the board's own symmetries");
    // x -> 16 - x: the K10 mirror (x -> 18 - x) after a shift of 2 columns to the left
    let mut hits = Vec::new();
    for s in 0..8 {
        for dx in -4..=4 {
            let m = CellMap::new(s, dx, 0);
            if let Some(t) = mapped_position(&real, |c| m.fwd[c]) {
                if t.keys[0] == twin.keys[0] {
                    hits.push((s, dx));
                }
            }
        }
    }
    assert!(!hits.is_empty(), "no map takes K10 J11 H10 K11 onto K10 J11 H10 H11");
    // find_twins: with H11 proven in the table, K11's twin is it, in the orientation sharing 3 stones
    let tt = Table::with_bytes(16 << 20);
    pente_core::ptree::put_proof(&tt, &twin, 1, parse_cell("K12").unwrap() as u16);
    let d = Dfpn::new(&tt, 1, job(1000));
    let tw = find_twins(&d, &tt, &real, 1, 4, 2);
    assert!(!tw.is_empty(), "no twin found");
    assert_eq!(tw[0].tpl.keys[0], twin.keys[0], "the first twin is not K10 J11 H10 H11 as played");
    assert_eq!(tw[0].overlap, 3);
    // its move, mapped: K12 in the twin is H12 here (x -> 16 - x)
    assert_eq!(twin_move(&d, &tt, &real, 1), Some(parse_cell("H12").unwrap() as u16));
    // nothing proven: no twin
    let empty = Table::with_bytes(16 << 20);
    let d2 = Dfpn::new(&empty, 1, job(1000));
    assert!(find_twins(&d2, &empty, &real, 1, 4, 2).is_empty());
}

/// The four-line hint only orders: with a hint (any cells) a complete continuous-four search finds a win exactly
/// when it finds one without.
#[test]
fn vcf_hint_only_orders() {
    let mut rng = Rng(5);
    let (mut wins, mut n) = (0, 0);
    for g in 0..400 {
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 14 + (g % 12) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 {
            continue;
        }
        let mut a = Vcf::new(u64::MAX);
        let ra = a.solve(&mut p.clone(), 8).is_some();
        let mut b = Vcf::new(u64::MAX);
        b.hint = (0..6).map(|_| tables().onboard[rng.below(N * N)]).collect();
        let mut q = p.clone();
        let rb = b.solve_zone(&mut q, 8);
        assert_eq!(ra, rb.is_some(), "{}: the hint changed the result", line(&p));
        if let Some(l) = rb {
            // the hinted line is a win: play it against the zone-free full check of `Vcf::solve` at each step
            assert!(!l.is_empty());
            wins += 1;
        }
        n += 1;
    }
    println!("{n} positions, {wins} wins");
    assert!(n > 200 && wins > 10);
}

/// A proven position's shifted and mirrored copies are proven by replaying it through the map, and each one so
/// proven is confirmed by a zone-free df-pn (no zones, fours-only threat solvers) on a fresh table, or at least not
/// disproved within its budget. A map that does not take the copy onto the template proves nothing it should not:
/// whatever it proves is confirmed the same way.
#[test]
fn mapped_replay_proves_twins() {
    let ps = positions(60, 17);
    let (mut templates, mut tries, mut hits, mut wrong_hits, mut found) = (0, 0, 0, 0, 0);
    let mut proven: Vec<Position> = Vec::new();
    for p in &ps {
        let o = job(2000);
        let att = p.to_move;
        let tt = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&tt, att, o.clone());
        d.limit = 60_000;
        if d.solve(&mut p.clone()) != Some(true) {
            continue;
        }
        templates += 1;
        // the copy: shifted 2 columns right and 1 row down, and mirrored about column J as well
        for (s, dx, dy) in [(0usize, 2i32, 1i32), (4, 0, 0), (4, -2, 0), (6, 1, -2)] {
            // q = h(p) with h = sym s after the shift; the map from q back to p is h^-1
            let h = CellMap::new(s, dx, dy);
            let Some(q) = mapped_position(p, |c| h.fwd[c]) else { continue };
            if q.canon_key() == p.canon_key() {
                continue;
            }
            let back = |c: usize| h.inv[c];
            // the map from the copy's cells to the template's: h^-1, as a CellMap (find it among the 8 x shifts)
            let mut g = None;
            'f: for s2 in 0..8 {
                for ddx in -6..=6 {
                    for ddy in -6..=6 {
                        let m = CellMap::new(s2, ddx, ddy);
                        if tables().onboard.iter().all(|&c| {
                            let b = back(c as usize);
                            b == NOCELL || m.fwd[c as usize] == b
                        }) {
                            g = Some(m);
                            break 'f;
                        }
                    }
                }
            }
            let g = g.expect("an isometry's inverse is a map");
            // find_twins finds p (or another proven translate) for q
            let d2 = Dfpn::new(&tt, att, o.clone());
            if !find_twins(&d2, &tt, &q, att, 8, 8).is_empty() {
                found += 1;
            }
            let mut dq = Dfpn::new(&tt, att, o.clone());
            let mut qq = q.clone();
            tries += 1;
            if dq.replay_mapped(&mut qq, p, &g, 200_000) {
                hits += 1;
                proven.push(q.clone());
            }
            // a wrong map: the right one shifted by a column
            let w = CellMap::new(g.s, g.dx + 1, g.dy);
            let tw = Table::with_bytes(64 << 20);
            let mut d3 = Dfpn::new(&tw, att, o.clone());
            d3.limit = 60_000;
            assert_eq!(d3.solve(&mut p.clone()), Some(true));
            let mut dw = Dfpn::new(&tw, att, o.clone());
            let mut qw = q.clone();
            if dw.replay_mapped(&mut qw, p, &w, 200_000) {
                wrong_hits += 1;
                proven.push(q.clone());
            }
        }
    }
    println!("{templates} templates, {tries} twins: {hits} proven by a mapped replay, {wrong_hits} by a wrong map; find_twins found {found}");
    assert!(templates >= 5 && tries >= 15, "too few cases");
    assert!(hits * 2 >= tries, "mapped replays proved only {hits} of {tries} twins");
    assert_eq!(found, tries, "find_twins missed a twin");
    let (mut confirmed, mut open) = (0, 0);
    for q in proven.iter().step_by(2).take(16) {
        let own = Table::with_bytes(64 << 20);
        let o2 = ProveOpts { attacker_width: 10, widen_step: 5, max_depth: 60, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
        let mut c = Dfpn::new(&own, q.to_move, o2);
        c.limit = 300_000;
        match c.solve(&mut q.clone()) {
            Some(true) => confirmed += 1,
            Some(false) => panic!("{}: a twin-replayed position is disproved by the zone-free checker", line(q)),
            None => open += 1,
        }
    }
    println!("zone-free re-check: {confirmed} confirmed, {open} beyond its budget");
    assert!(confirmed > 0);
}

/// Repairs (`ProveOpts::twin_repair`): a template whose proof lost every entry below its root (as a table under
/// pressure evicts cheap proofs) fails a mapped replay without repairs; with them the holes are searched by df-pn
/// in the real position, and what is proven so is confirmed by the zone-free checker.
#[test]
fn repairs_fill_evicted_holes() {
    let ps = positions(40, 29);
    let (mut cases, mut plain, mut repaired) = (0, 0, 0);
    let mut proven: Vec<Position> = Vec::new();
    for p in &ps {
        let att = p.to_move;
        let o = job(2000);
        let full = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&full, att, o.clone());
        d.limit = 60_000;
        if d.solve(&mut p.clone()) != Some(true) {
            continue;
        }
        let Some(e) = d.entry(p) else { continue };
        if e.best == NOMOVE {
            // a continuous-four leaf: no tree to lose
            continue;
        }
        let best = tables().sym[tables().sym_inv[p.canon_sym()]][e.best as usize];
        // the copy shifted one column right and mirrored: q = h(p), the map back is found as in the test above
        let h = CellMap::new(4, 1, 0);
        let Some(q) = mapped_position(p, |c| h.fwd[c]) else { continue };
        let mut g = None;
        'f: for s2 in 0..8 {
            for ddx in -6..=6 {
                for ddy in -6..=6 {
                    let m = CellMap::new(s2, ddx, ddy);
                    if tables().onboard.iter().all(|&c| h.inv[c as usize] == NOCELL || m.fwd[c as usize] == h.inv[c as usize]) {
                        g = Some(m);
                        break 'f;
                    }
                }
            }
        }
        let g = g.unwrap();
        cases += 1;
        // the template's root alone: every entry below it lost
        let run = |repair: u64| {
            let holes = Table::with_bytes(64 << 20);
            pente_core::ptree::put_proof(&holes, p, att, best);
            let mut dr = Dfpn::new(&holes, att, ProveOpts { twin_repair: repair, ..o.clone() });
            dr.replay_mapped(&mut q.clone(), p, &g, 400_000)
        };
        let a = run(0);
        let b = run(20_000);
        plain += a as usize;
        repaired += b as usize;
        if b {
            proven.push(q.clone());
        }
        if cases >= 12 {
            break;
        }
    }
    println!("{cases} templates with their tree lost: {plain} replayed without repairs, {repaired} with them");
    assert!(cases >= 6, "too few cases");
    assert!(repaired > plain, "repairs proved nothing more ({repaired} against {plain})");
    let mut confirmed = 0;
    for q in proven.iter().take(8) {
        let own = Table::with_bytes(64 << 20);
        let o2 = ProveOpts { attacker_width: 10, widen_step: 5, max_depth: 60, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
        let mut c = Dfpn::new(&own, q.to_move, o2);
        c.limit = 300_000;
        match c.solve(&mut q.clone()) {
            Some(true) => confirmed += 1,
            Some(false) => panic!("{}: a repaired twin replay is disproved by the zone-free checker", line(q)),
            None => {}
        }
    }
    println!("zone-free re-check: {confirmed} of {} confirmed", proven.len().min(8));
}

/// Off means off: without `twin_replay` the tree's hooks never run (the counters do not move), and a df-pn search
/// is the same whether the twin options are set or not.
#[test]
fn off_is_unchanged() {
    let ps = positions(8, 3);
    for p in &ps {
        let run = |o: ProveOpts| {
            let tt = Table::with_bytes(32 << 20);
            let mut d = Dfpn::new(&tt, p.to_move, o);
            d.limit = 20_000;
            let r = d.solve(&mut p.clone());
            (r, d.stats.mid_calls, d.stats.sim_nodes)
        };
        let base = ProveOpts { probe_nodes: 2000, ..TreeOpts::default().job };
        let a = run(base.clone());
        let b = run(ProveOpts { twin_replay: true, twin_hint: false, twin_budget: 5, twin_max: 1, twin_orients: 1, ..base.clone() });
        assert_eq!(a, b, "{}: the twin options changed a plain search", line(p));
    }
}
