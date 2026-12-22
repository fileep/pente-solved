//! Capture threats in the continuous-four solver (`Vcf::capture_threats`): one capture from a capture win, a move
//! threatening a capture forces like a four, and a capture can force by opening a four or by being the fourth
//! capture with another to come (from three captures; at any capture count with `Vcf::capture_opens`). Both
//! modes are checked: the default (`capture_opens` off) and the wider one.
//!
//! The solver's claim is checked here by a full-width test that shares none of its defender logic: at every
//! attacker node the attacker plays the solver's move (a fresh search), and at every defender node every legal
//! move is played; a defender move must then leave the attacker a win at once (checked by playing it: `make`
//! sets the winner by the rules) or a fresh solver win one attacker move shorter. A defender answer missing from
//! the solver's answer set would show up as a reply after which the solver has no win.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::threat::*;

/// How a full-width check ended: proven, refuted (the reply line), or out of budget.
#[derive(Debug)]
enum Check {
    Proven,
    Refuted(String),
    Budget,
}

/// The attacker (to move in `p`) wins within `depth` attacker moves against every legal defender reply, playing
/// the move of a fresh capture-threat VCF (`capture_opens` as given) at each of its nodes.
fn full_width(p: &mut Position, depth: i32, opens: bool, nodes: &mut u64) -> Check {
    let att = p.to_move;
    let def = 3 - att;
    *nodes += 1;
    if *nodes > 20_000 {
        return Check::Budget;
    }
    if let Some(w) = p.winning_move(att) {
        p.make(w);
        let ok = p.winner == att;
        p.undo();
        return if ok { Check::Proven } else { Check::Refuted(format!("{} does not win", cell_name(w))) };
    }
    if depth <= 0 {
        return Check::Refuted("depth".into());
    }
    let Some(line) = Vcf::with_bits(1_000_000, 16).with_capture_threats(true).with_capture_opens(opens).solve(p, depth) else {
        return Check::Refuted("the solver has no win here".into());
    };
    let m = line[0];
    p.make(m);
    let mut res = Check::Proven;
    if p.winner != att {
        assert_eq!(p.winner, 0);
        for r in p.legal_moves() {
            p.make(r);
            let c = if p.winner == def {
                Check::Refuted("the defender wins at once".into())
            } else if p.winner == att {
                Check::Proven
            } else {
                full_width(p, depth - 1, opens, nodes)
            };
            p.undo();
            match c {
                Check::Proven => {}
                Check::Refuted(why) => {
                    res = Check::Refuted(format!("{} {} {why}", cell_name(m), cell_name(r)));
                    break;
                }
                Check::Budget => {
                    res = Check::Budget;
                    break;
                }
            }
        }
    }
    p.undo();
    res
}

fn names(v: &[usize]) -> Vec<String> {
    v.iter().map(|&c| cell_name(c)).collect()
}

/// A position from Player 1 stones `p1` and Player 2 stones `p2`, played alternately from Player 1 (no legality
/// checks), after `caps` captures by Player 2 in the corners.
fn build(p1: &[(usize, usize)], p2: &[(usize, usize)], caps: usize) -> Position {
    let mut p = Position::new(false);
    for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
        for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
            p.make(c);
        }
    }
    assert_eq!(p.captures[2] as usize, caps);
    for i in 0..p1.len().max(p2.len()) {
        if let Some(&(x, y)) = p1.get(i) {
            p.make(idx(x, y));
        }
        if let Some(&(x, y)) = p2.get(i) {
            p.make(idx(x, y));
        }
    }
    p.check_counters().unwrap();
    p
}

/// Player 1 fillers far from everything and from each other (no two in a window).
const FILL1: [(usize, usize); 6] = [(0, 12), (6, 16), (18, 18), (18, 12), (18, 6), (6, 2)];

#[test]
fn double_capture_threat_is_a_win() {
    // Player 2 (four captures, to move) plays J10 (9,9): it flanks the Player 1 pairs (10,9)-(11,9) and
    // (9,10)-(9,11), whose far flanks are empty, and Player 1 can block only one of the two captures.
    let p1 = [(10, 9), (11, 9), (9, 10), (9, 11), FILL1[0], FILL1[1]];
    let p2 = [(3, 14), (15, 4), (15, 15), (14, 10), (4, 9)];
    let mut p = build(&p1, &p2, 4);
    assert_eq!(p.to_move, 2);
    assert!(p.winning_move(2).is_none() && p.winning_move(1).is_none());
    assert!(Vcf::new(100_000).with_capture_threats(false).solve(&mut p, 10).is_none(), "no win by fours");
    let mut v = Vcf::new(100_000);
    assert!(v.capture_threats && !v.capture_opens, "the defaults");
    let line = v.solve(&mut p, 10).expect("a capture-threat win");
    assert_eq!(line[0], idx(9, 9), "{:?}", names(&line));
    assert!(v.last_ct > 0);
    let mut n = 0;
    let c = full_width(&mut p, 10, false, &mut n);
    assert!(matches!(c, Check::Proven), "{c:?}");
}

#[test]
fn capture_that_opens_two_fours_is_a_win() {
    // Player 2 rows (5..8, 5) and (5..8, 6), each closed by Player 1 at both ends; Player 1's (9,5)-(9,6) pair
    // is flanked by Player 2's (9,4). Capturing it from (9,7) opens both rows: two fours, two five cells.
    // Player 1's (10,3) and (5,8) close the diagonal (9,4) (8,5) (7,6), which would otherwise be a three.
    let p1 = [(4, 5), (9, 5), (4, 6), (9, 6), (10, 3), (5, 8), FILL1[0], FILL1[1], FILL1[2], FILL1[3]];
    let p2 = [(5, 5), (6, 5), (7, 5), (8, 5), (5, 6), (6, 6), (7, 6), (8, 6), (9, 4)];
    let mut p = build(&p1, &p2, 0);
    assert_eq!(p.to_move, 2);
    assert!(p.winning_move(2).is_none() && p.winning_move(1).is_none() && p.n4(2) == 0);
    assert!(Vcf::new(100_000).with_capture_threats(false).solve(&mut p, 10).is_none(), "no win by fours alone");
    // with no captures yet, only `capture_opens` tries the capture
    assert!(Vcf::new(100_000).solve(&mut p, 10).is_none(), "the default tries captures only from three captures");
    let mut v = Vcf::new(100_000).with_capture_opens(true);
    let line = v.solve(&mut p, 10).expect("the capture opens a double four");
    assert_eq!(line[0], idx(9, 7), "{:?}", names(&line));
    let mut n = 0;
    let c = full_width(&mut p, 10, true, &mut n);
    assert!(matches!(c, Check::Proven), "{c:?}");
}

/// A random local game after `caps` captures by Player 2 in the corners.
fn random_game(rng: &mut Rng, caps: usize, plies: usize) -> Position {
    let mut p = Position::new(false);
    for &(x, y) in [(0usize, 0usize), (12, 0), (0, 18), (12, 18)].iter().take(caps) {
        for c in [idx(x + 1, y), idx(x, y), idx(x + 2, y), idx(x + 3, y)] {
            p.make(c);
        }
    }
    let start = p.move_count;
    while p.winner == 0 && p.move_count < start + plies {
        let mut near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[0][c] > 0 && cheb(c, CENTER) <= 7).collect();
        if near.is_empty() {
            near.push(CENTER);
        }
        p.make(near[rng.below(near.len())]);
    }
    p
}

/// A random local game after `c1` captures by Player 1 and `c2` by Player 2 (c1 <= c2 <= 4), made on the edges:
/// for each of the first `c1`, Player 1 takes a vertical pair on an edge column and Player 2 a horizontal pair in
/// a corner (eight moves); the rest are Player 2's corner captures alone.
fn random_game_both(rng: &mut Rng, c1: usize, c2: usize, plies: usize) -> Position {
    assert!(c1 <= c2 && c2 <= 4);
    let mut p = Position::new(false);
    let corners = [(0usize, 0usize), (12, 0), (0, 18), (12, 18)];
    let edges = [(18usize, 3usize), (18, 8), (18, 13), (0, 8)];
    for (i, &(qx, qy)) in corners.iter().enumerate().take(c2) {
        if i < c1 {
            let (px, py) = edges[i];
            for c in [idx(px, py), idx(px, py + 1), idx(qx + 1, qy), idx(px, py + 2), idx(px, py + 3), idx(qx, qy), idx(qx + 2, qy), idx(qx + 3, qy)] {
                p.make(c);
            }
        } else {
            for c in [idx(qx + 1, qy), idx(qx, qy), idx(qx + 2, qy), idx(qx + 3, qy)] {
                p.make(c);
            }
        }
    }
    assert_eq!((p.captures[1] as usize, p.captures[2] as usize), (c1, c2));
    let start = p.move_count;
    while p.winner == 0 && p.move_count < start + plies {
        let mut near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[0][c] > 0 && cheb(c, CENTER) <= 7).collect();
        if near.is_empty() {
            near.push(CENTER);
        }
        p.make(near[rng.below(near.len())]);
    }
    p
}

/// As `vcf_fuzz`, with both sides holding captures (Player 1, Player 2: (1, 3), (3, 3), (2, 4), (3, 4), (4, 4)) and
/// the side to move attacking, so that the defender too is often one capture from a capture win (its captures
/// and capture wins are among the answers).
fn vcf_fuzz_both(seed: u64, games: usize, opens: bool) -> (usize, usize, usize, usize, Vec<String>) {
    let mut rng = Rng(seed);
    let (mut claims, mut new, mut proven, mut budget) = (0, 0, 0, 0);
    let mut bad = Vec::new();
    let combos = [(1, 3), (3, 3), (2, 4), (3, 4), (4, 4)];
    for g in 0..games {
        let (c1, c2) = combos[g % combos.len()];
        let mut p = random_game_both(&mut rng, c1, c2, 15 + (g % 24));
        let (att, def) = (p.to_move, 3 - p.to_move);
        if p.winner != 0 || p.n4(def) > 0 || p.winning_move(att).is_some() || p.winning_move(def).is_some() {
            continue;
        }
        let mut v = Vcf::with_bits(50_000, 16).with_capture_threats(true).with_capture_opens(opens);
        if v.solve(&mut p, 10).is_none() || v.last_ct == 0 {
            continue;
        }
        claims += 1;
        if Vcf::with_bits(200_000, 16).with_capture_threats(false).solve(&mut p, 10).is_none() {
            new += 1;
        }
        let mut n = 0;
        match full_width(&mut p, 10, opens, &mut n) {
            Check::Proven => proven += 1,
            Check::Budget => budget += 1,
            Check::Refuted(why) => bad.push(format!("game {g} ({c1}, {c2} captures) {:?}: {why}", names(&p.moves()))),
        }
    }
    (claims, new, proven, budget, bad)
}

#[test]
fn capture_threat_vcfs_survive_full_width_defence_both_sides_capturing() {
    let (claims, new, proven, budget, bad) = vcf_fuzz_both(41, 1500, false);
    println!("both sides capturing: {claims} capture-threat VCF wins ({new} not found by fours alone): {proven} proven full width, {budget} over the checker's budget, {} refuted", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("; "));
    assert!(claims >= 20 && proven * 10 >= claims * 9, "{claims} claims, {proven} proven");
}

/// df-pn treats a capture-win threat (one capture from a capture win, a capture on the board, no four) as a forced
/// node at both kinds of node: the list is the threatening side's capture cells and the side to move's captures.
#[test]
fn dfpn_capture_win_threat_is_a_forced_node() {
    // Player 2 (four captures) can take (10,9)+(11,9) from (12,9); Player 1, to move, can take (5,5)+(6,5) from (7,5).
    // Player 1's three on row 12 gives it counter fours, which the zone lists include and the forced list does not
    let p1 = [(10, 9), (11, 9), (4, 5), (3, 12), (4, 12), (5, 12)];
    let p2 = [(9, 9), (5, 5), (6, 5), (16, 2), (2, 16), (16, 16)];
    let pos = build(&p1, &p2, 4);
    assert_eq!(pos.to_move, 1);
    assert!(pos.winning_move(1).is_none() && pos.n4(2) == 0 && pos.winning_move(2) == Some(idx(12, 9)));
    let want = {
        let mut v = vec![idx(7, 5) as u16, idx(12, 9) as u16];
        v.sort_unstable();
        v
    };
    let tt = Table::with_bytes(1 << 22);
    for attacker in [2u8, 1] {
        let mut d = Dfpn::new(&tt, attacker, ProveOpts { probe_nodes: 5000, ..Default::default() });
        let mut rs = d.root_replies(&mut pos.clone());
        rs.sort_unstable();
        assert_eq!(rs, want, "attacker {attacker}");
        assert_eq!(d.stats.capture_forced, 1);
    }
    // without capture threats, or in the zone-free checker, the defender gets its usual (longer) lists
    let mut d = Dfpn::new(&tt, 2, ProveOpts { probe_nodes: 5000, capture_threats: false, ..Default::default() });
    let rs = d.root_replies(&mut pos.clone());
    assert!(rs.len() > 2 && want.iter().all(|c| rs.contains(c)), "{} replies", rs.len());
    assert_eq!(d.stats.capture_forced, 0);
    let mut d = Dfpn::new(&tt, 2, ProveOpts { probe_nodes: 5000, no_zone: true, ..Default::default() });
    assert_eq!(d.root_replies(&mut pos.clone()).len(), pos.legal_moves().len());
}

/// Random positions with Player 2 to move and three or four captures (`caps` None; else that many): every
/// capture-threat VCF the solver claims (one that uses a non-four attacker move somewhere in its tree) must
/// survive full-width defence. Returns (claims, of them not found by fours alone, proven, budget, refutations).
fn vcf_fuzz(seed: u64, games: usize, opens: bool, caps: Option<usize>) -> (usize, usize, usize, usize, Vec<String>) {
    let mut rng = Rng(seed);
    let (mut claims, mut new, mut proven, mut budget) = (0, 0, 0, 0);
    let mut bad = Vec::new();
    for g in 0..games {
        let caps = caps.unwrap_or(3 + g % 2);
        let mut p = random_game(&mut rng, caps, 15 + (g % 24));
        if p.winner != 0 || p.to_move != 2 || p.n4(1) > 0 || p.winning_move(2).is_some() || p.winning_move(1).is_some() {
            continue;
        }
        let mut v = Vcf::with_bits(50_000, 16).with_capture_threats(true).with_capture_opens(opens);
        if v.solve(&mut p, 10).is_none() || v.last_ct == 0 {
            continue;
        }
        claims += 1;
        if Vcf::with_bits(200_000, 16).with_capture_threats(false).solve(&mut p, 10).is_none() {
            new += 1;
        }
        let mut n = 0;
        match full_width(&mut p, 10, opens, &mut n) {
            Check::Proven => proven += 1,
            Check::Budget => budget += 1,
            Check::Refuted(why) => bad.push(format!("game {g} {:?}: {why}", names(&p.moves()))),
        }
    }
    (claims, new, proven, budget, bad)
}

#[test]
fn capture_threat_vcfs_survive_full_width_defence() {
    let (claims, new, proven, budget, bad) = vcf_fuzz(5, 1500, false, None);
    println!("{claims} capture-threat VCF wins ({new} not found by fours alone): {proven} proven full width, {budget} over the checker's budget, {} refuted", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("; "));
    assert!(claims >= 30 && proven * 10 >= claims * 9, "{claims} claims, {proven} proven");
}

/// The same with `capture_opens`, after 0 to 4 Player 2 captures (captures that open a four count at any
/// capture count).
#[test]
fn capture_opening_vcfs_survive_full_width_defence() {
    let (mut claims, mut proven) = (0, 0);
    for caps in 0..=4 {
        let (c, new, p, budget, bad) = vcf_fuzz(6 + caps as u64, 600, true, Some(caps));
        println!("{caps} captures: {c} VCF wins using captures or capture threats ({new} not found by fours alone): {p} proven full width, {budget} over the checker's budget, {} refuted", bad.len());
        assert!(bad.is_empty(), "{}", bad.join("; "));
        claims += c;
        proven += p;
    }
    assert!(claims >= 30 && proven * 10 >= claims * 9, "{claims} claims, {proven} proven");
}

#[test]
#[ignore] // a few minutes: cargo test --release --test capture_threats -- --ignored --nocapture
fn capture_threat_vcfs_survive_full_width_defence_long() {
    let mut bad = Vec::new();
    for (seed, opens) in [(11, false), (12, false), (13, true), (14, true)] {
        let (claims, new, proven, budget, b) = vcf_fuzz(seed, 5000, opens, None);
        println!("seed {seed}, capture_opens {opens}: {claims} capture-threat VCF wins ({new} not found by fours alone): {proven} proven full width, {budget} over budget, {} refuted", b.len());
        bad.extend(b);
    }
    for caps in 0..=2 {
        let (claims, new, proven, budget, b) = vcf_fuzz(20 + caps as u64, 3000, true, Some(caps));
        println!("{caps} captures, capture_opens: {claims} VCF wins using captures ({new} not found by fours alone): {proven} proven full width, {budget} over budget, {} refuted", b.len());
        bad.extend(b);
    }
    for (seed, opens) in [(42, false), (43, true)] {
        let (claims, new, proven, budget, b) = vcf_fuzz_both(seed, 5000, opens);
        println!("both sides capturing, seed {seed}, capture_opens {opens}: {claims} capture-threat VCF wins ({new} not found by fours alone): {proven} proven full width, {budget} over budget, {} refuted", b.len());
        bad.extend(b);
    }
    assert!(bad.is_empty(), "{}", bad.join("; "));
}

/// df-pn with capture threats (zones, pass proofs and replays as by default) against an independent checker:
/// for positions it proves where Player 2 is one capture from a capture win and its search used a capture-threat
/// continuous four, every legal reply to the proof's first move is played, and the attacker must still win
/// there by a win at once, by continuous fours without capture threats, or by a df-pn search with zones,
/// pass proofs, replays and capture threats off (every quiet defender node full width). A reply where the
/// defender wins at once, or that the checker disproves, is a failure; a reply beyond the checker's budget is
/// counted as open. `opens`: df-pn with `capture_opens`. Returns (proofs, replies, confirmed, open, failures).
fn dfpn_diff(seed: u64, want: usize, games: usize, opens: bool) -> (usize, usize, usize, usize, Vec<String>) {
    let mut rng = Rng(seed);
    let (mut proofs, mut replies, mut confirmed, mut open) = (0, 0, 0, 0);
    let mut bad = Vec::new();
    for g in 0..games {
        if proofs >= want {
            break;
        }
        let caps = 3 + g % 2;
        let mut p = random_game(&mut rng, caps, 14 + (g % 20));
        if p.winner != 0 || p.to_move != 2 || p.n4(1) > 0 || p.winning_move(2).is_some() || p.winning_move(1).is_some() {
            continue;
        }
        // not a plain continuous-four win: the proof has to go through df-pn's own nodes
        if Vcf::with_bits(50_000, 16).with_capture_opens(opens).solve(&mut p, 10).is_some() {
            continue;
        }
        let tt = Table::with_bytes(32 << 20);
        let o = ProveOpts { attacker_width: 6, max_depth: 40, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, capture_opens: opens, ..Default::default() };
        assert!(o.capture_threats);
        let mut d = Dfpn::new(&tt, 2, o);
        d.limit = 20_000;
        if d.solve(&mut p) != Some(true) || d.stats.vcf_ct_wins + d.stats.zone_ct + d.stats.capture_forced == 0 {
            continue;
        }
        let Some(&first) = d.main_line(&p, 1).first() else { continue };
        proofs += 1;
        p.make(first);
        if p.winner == 2 {
            p.undo();
            continue;
        }
        for r in p.legal_moves() {
            replies += 1;
            let mut q = p.clone();
            q.make(r);
            if q.winner == 1 {
                bad.push(format!("game {g} {:?} {}: the defender wins at once", names(&p.moves()), cell_name(r)));
                continue;
            }
            let at_once = q.winner == 2 || q.winning_move(2).is_some_and(|w| {
                let mut z = q.clone();
                z.make(w);
                z.winner == 2
            });
            if at_once || Vcf::with_bits(100_000, 16).with_capture_threats(false).solve(&mut q, 10).is_some() {
                confirmed += 1;
                continue;
            }
            let own = Table::with_bytes(16 << 20);
            let o2 = ProveOpts { attacker_width: 8, max_depth: 40, pass_proofs: false, simulate: false, no_zone: true, capture_threats: false, probe_nodes: 5000, ..Default::default() };
            let mut c = Dfpn::new(&own, 2, o2);
            c.limit = 60_000;
            match c.solve(&mut q) {
                Some(true) => confirmed += 1,
                Some(false) => bad.push(format!("game {g} {:?} {}: the checker disproves (width 8)", names(&p.moves()), cell_name(r))),
                None => open += 1,
            }
        }
    }
    (proofs, replies, confirmed, open, bad)
}

#[test]
fn dfpn_capture_threat_proofs_survive_every_reply() {
    let (proofs, replies, confirmed, open, bad) = dfpn_diff(21, 4, 3000, false);
    println!("{proofs} df-pn proofs using capture threats; {replies} replies to their first move: {confirmed} confirmed independently, {open} beyond the checker's budget, {} failures", bad.len());
    assert!(bad.is_empty(), "{}", bad.join("; "));
    assert!(proofs > 0);
}

#[test]
#[ignore] // tens of minutes: cargo test --release --test capture_threats dfpn -- --ignored --nocapture
fn dfpn_capture_threat_proofs_survive_every_reply_long() {
    let mut bad = Vec::new();
    for (seed, opens) in [(31, false), (32, false), (33, false), (34, true), (35, true)] {
        let (proofs, replies, confirmed, open, b) = dfpn_diff(seed, 12, 20_000, opens);
        println!("seed {seed}, capture_opens {opens}: {proofs} df-pn proofs using capture threats; {replies} replies: {confirmed} confirmed independently, {open} beyond the checker's budget, {} failures", b.len());
        bad.extend(b);
    }
    assert!(bad.is_empty(), "{}", bad.join("; "));
}
