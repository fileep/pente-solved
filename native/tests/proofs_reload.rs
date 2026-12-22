//! Proofs saved to disk and reloaded into a fresh table must still be replayable as templates: a complete format 3
//! file holds every proof, the cheap ones in a proof's tree included (four-threat leaves, replays, nodes decided at
//! once), and reloads them as ordinary proofs. A partial file (searched proofs only, as format 2 kept) reloads its
//! proofs tagged `LOADED`: they answer "proven", and the pass stage does not try to replay them.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::{Input, Outcome, Prior, TreeOpts, execute, prior, sym_replies};
use pente_core::threat::*;
use std::sync::atomic::AtomicBool;

fn opts() -> ProveOpts {
    ProveOpts { attacker_width: 6, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() }
}

/// what `pente dfpn` searches with by default
fn cmd_opts() -> ProveOpts {
    ProveOpts { attacker_width: 6, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_cands: 0, hidden_nodes: 800, def_vcf_div: 1, eval_init: 0, widen_step: 0, sim_siblings: 0, eps_div: 4, ..Default::default() }
}

/// the independent checker: no zones (every legal defender move at quiet nodes), no pass proofs, no replays
fn zone_free() -> ProveOpts {
    ProveOpts { attacker_width: 8, max_depth: 60, pass_proofs: false, simulate: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() }
}

fn tmp(name: &str) -> String {
    let d = std::env::temp_dir().join(format!("pente-proofs-reload-{}-{name}", std::process::id()));
    d.to_string_lossy().into_owned()
}

fn moves(s: &str) -> Vec<usize> {
    s.split(' ').map(|c| parse_cell(c).unwrap()).collect()
}

/// the empty cell farthest from every stone
fn far_cell(p: &Position) -> usize {
    let stones: Vec<usize> = p.moves();
    p.legal_moves().into_iter().max_by_key(|&c| stones.iter().map(|&s| cheb(c, s)).min().unwrap_or(99)).unwrap()
}

/// `x` (attacker to move) with an extra defender stone at `r`, the attacker to move again: the position a reply
/// `r` gives when `x` is the pass position of a defender node
fn with_defender_stone(x: &Position, r: usize) -> Position {
    let mut q = x.clone();
    flip_side(&mut q);
    q.make(r);
    q
}

/// Replays the table's proof of `x` into `q` with a fresh search (no move cache from the search that proved `x`).
fn replay_in(tt: &Table, att: u8, q: &Position, x: &Position) -> (bool, [u64; 5]) {
    let mut d = Dfpn::new(tt, att, opts());
    let mut q = q.clone();
    let ok = d.replay(&mut q, x, 1_000_000);
    (ok, d.stats.sim_fail)
}

/// One MID call on the defender node whose pass position is `x`: its pass stage replays `x`'s proof against the
/// replies when the table holds it as a replayable proof, and skips it for a `LOADED` one. Returns the pass
/// proofs the stage used.
fn pass_stage_uses(tt: &Table, att: u8, x: &Position) -> u64 {
    let mut d = Dfpn::new(tt, att, opts());
    d.limit = 1;
    let mut n = x.clone();
    flip_side(&mut n);
    d.solve(&mut n);
    d.stats.pass_proven
}

struct Reload {
    /// replays: in the search's own table, after a complete reload, after a partial (searched proofs) reload
    ok: [bool; 3],
    fail: [[u64; 5]; 3],
    /// the pass stage's use of the template: complete reload, partial reload
    pass_used: [u64; 2],
    q: Position,
}

/// Proves `p`, saves the table (every proof: a complete file; searched proofs only: a partial one), and replays
/// `p`'s proof into `p` plus a far defender stone, in the search's own table and in fresh tables loaded from each
/// file.
fn reload_and_replay(p: &Position, limit: u64) -> Option<Reload> {
    let att = p.to_move;
    let a = Table::with_bytes(64 << 20);
    let mut d = Dfpn::new(&a, att, opts());
    d.limit = limit;
    if d.solve(&mut p.clone()) != Some(true) {
        return None;
    }
    let q = with_defender_stone(p, far_cell(p));
    assert!(a.get(table_key(&q, att)).is_none());
    // saved before any replay, so the files do not hold the replayed position's proof
    let (all, searched) = (tmp("all.bin"), tmp("searched.bin"));
    let sa = a.save_proofs_with(&all, SaveOpts { tournament: Some(p.tournament), ..SaveOpts::default() }).unwrap();
    let ss = a.save_proofs_with(&searched, SaveOpts { min_work: 3, tournament: Some(p.tournament), ..SaveOpts::default() }).unwrap();
    assert!(sa.complete && !ss.complete);
    assert!(sa.saved > ss.saved);
    let (ok_a, fa) = replay_in(&a, att, &q, p);
    let lo = LoadOpts { tournament: Some(p.tournament), ..LoadOpts::default() };
    let b = Table::with_bytes(64 << 20);
    let rb = b.load_proofs_with(&all, lo).unwrap();
    assert!(rb.complete && rb.records == sa.saved && rb.stored == sa.saved, "{rb}");
    assert!(b.get(table_key(&q, att)).is_none());
    assert!(b.get(table_key(p, att)).is_some_and(|e| e.pn == 0 && e.width != LOADED));
    let used_b = pass_stage_uses(&b, att, p);
    let (ok_b, fb) = replay_in(&b, att, &q, p);
    let c = Table::with_bytes(64 << 20);
    let rc = c.load_proofs_with(&searched, lo).unwrap();
    assert!(!rc.complete && rc.stored == ss.saved, "{rc}");
    // a partial file's proofs answer "proven" but are not templates
    assert!(c.get(table_key(p, att)).is_some_and(|e| e.pn == 0 && e.width == LOADED));
    let used_c = pass_stage_uses(&c, att, p);
    let (ok_c, fc) = replay_in(&c, att, &q, p);
    let _ = std::fs::remove_file(&all);
    let _ = std::fs::remove_file(&searched);
    Some(Reload { ok: [ok_a, ok_b, ok_c], fail: [fa, fb, fc], pass_used: [used_b, used_c], q })
}

const TEST_POS: &str = "K10 O16 E15 D15 P16 C16 J9 C17 B15 J10 H9 D17 C14 E18 E17 J11 Q16 N16";

/// A proof reloaded from a complete format 3 file replays into a sibling position exactly as it does in the table
/// that found it, and the pass stage uses it. From a partial file (the searched proofs alone, what format 2 kept)
/// it reloads tagged `LOADED`, and the pass stage skips it. A fresh search proves the replayed position as well
/// (a sanity check with the same machinery; the zone-free check is `reloaded_replay_zone_free_check`).
#[test]
fn reloaded_proof_replays_like_the_original() {
    let p = Position::from_moves(&moves(TEST_POS), true).unwrap();
    let r = reload_and_replay(&p, 20_000).expect("the position is proven");
    assert!(r.ok[0], "replay in the search's own table: {:?}", r.fail[0]);
    assert!(r.ok[1], "replay after reloading every proof: failures {:?}", r.fail[1]);
    assert_eq!(r.pass_used, [1, 0], "the pass stage uses a replayable template and skips a LOADED one");
    // expected, not asserted (it depends on how replays treat a template they cannot use): the replay from the
    // partial file fails
    println!("replay from the searched proofs alone: {} {:?}", r.ok[2], r.fail[2]);
    let att = p.to_move;
    let own = Table::with_bytes(64 << 20);
    let mut c = Dfpn::new(&own, att, opts());
    c.limit = 50_000;
    let mut q = r.q;
    assert_eq!(c.solve(&mut q), Some(true));
}

/// The replayed positions, checked by the zone-free checker (every defender move, no pass proofs, no replays):
/// `cargo test --release --test proofs_reload -- --ignored --nocapture zone_free`. Slow: the zone-free search did
/// not finish the tournament position within 300k MID calls; the second position is smaller.
#[test]
#[ignore]
fn reloaded_replay_zone_free_check() {
    let limit: u64 = std::env::var("ZONE_FREE_LIMIT").ok().and_then(|v| v.parse().ok()).unwrap_or(3_000_000);
    for (mv, lim) in [("K10 N10 A13 B14 K11 K9 M11 J10 M12 C15 B12 J9 J8 O9 P10 Q11", 15_000), (TEST_POS, 20_000)] {
        let p = Position::from_moves(&moves(mv), true).unwrap();
        let Some(r) = reload_and_replay(&p, lim) else {
            println!("{mv}: not proven");
            continue;
        };
        println!("{mv}: replays own {} complete {} partial {}", r.ok[0], r.ok[1], r.ok[2]);
        if !r.ok[1] {
            continue;
        }
        let own = Table::with_bytes(256 << 20);
        let mut c = Dfpn::new(&own, p.to_move, zone_free());
        c.limit = limit;
        let t0 = std::time::Instant::now();
        let v = c.solve(&mut r.q.clone());
        println!("{mv}: zone-free checker on the replayed position: {v:?} in {} MID calls, {:.0} s", c.stats.mid_calls, t0.elapsed().as_secs_f64());
        assert_ne!(v, Some(false), "the zone-free checker refutes a replayed proof");
    }
}

/// Table pressure and reloads, measured (prints, asserts nothing): the 11-stone main-line position is proven in a
/// small table (evictions), every proof and the searched proofs are saved, and its pass template is replayed into
/// the position plus three far stones in the same table, and in fresh tables of the same size loaded from each
/// file, then that position is solved. `cargo test --release --test proofs_reload -- --ignored --nocapture
/// pressure`; `PRESSURE_MB="64,3,1.5"` sets the table sizes.
#[test]
#[ignore]
fn reload_under_pressure() {
    let sizes: Vec<f64> = std::env::var("PRESSURE_MB").unwrap_or("64,3,1.5".into()).split(',').map(|x| x.trim().parse().unwrap()).collect();
    let x = Position::from_moves(&moves("K10 J11 H10 J10 J9 K8 J12 G11 K12 L12 H12"), false).unwrap();
    let mut tmpl = x.clone();
    flip_side(&mut tmpl);
    let mut y = x.clone();
    for m in ["A1", "T19", "A19"] {
        y.make(parse_cell(m).unwrap());
    }
    assert_eq!(y.to_move, 1);
    for mb in sizes {
        let bytes = (mb * (1u64 << 20) as f64) as usize;
        let a = {
            let mut t = Table::with_bytes(bytes);
            t.enable_counters();
            t
        };
        let mut d = Dfpn::new(&a, 1, cmd_opts());
        d.limit = 3_000_000;
        let r = d.solve(&mut x.clone());
        println!("{mb} MB: the 11 stones {r:?} in {} MID calls; replays {}/{} failures {:?}", d.stats.mid_calls, d.stats.sim_hits, d.stats.sim_tries, d.stats.sim_fail);
        println!("  table: {}", a.census_detail(usize::MAX));
        println!("  stores: {}", a.counts().unwrap());
        if r != Some(true) {
            continue;
        }
        let (all, searched) = (tmp("p-all.bin"), tmp("p-searched.bin"));
        let sa = a.save_proofs_with(&all, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
        let ss = a.save_proofs_with(&searched, SaveOpts { min_work: 3, tournament: Some(false), ..SaveOpts::default() }).unwrap();
        println!("  saved: every proof {} ({:.2} MB), searched {}", sa.saved, sa.bytes as f64 / (1u64 << 20) as f64, ss.saved);
        let lo = LoadOpts { tournament: Some(false), ..LoadOpts::default() };
        let run = |label: &str, t: &Table| {
            let mut d = Dfpn::new(t, 1, cmd_opts());
            let tp = t.get(table_key(&tmpl, 1));
            let ok = tp.is_some_and(|e| e.pn == 0) && d.replay(&mut y.clone(), &tmpl, 1_000_000);
            let (steps, fails) = (d.stats.sim_nodes, d.stats.sim_fail);
            let mut d2 = Dfpn::new(t, 1, cmd_opts());
            d2.limit = 300_000;
            let v = d2.solve(&mut y.clone());
            println!(
                "  {label}: template {}; replay {ok} in {steps} steps, failures {fails:?}; then the 3-stone sibling {v:?} in {} MID calls (replays {}/{}, failures {:?})",
                tp.map_or("missing".to_string(), |e| if e.pn != 0 { "not proven".into() } else if e.width == LOADED { "LOADED".into() } else { "proven".into() }),
                d2.stats.mid_calls,
                d2.stats.sim_hits,
                d2.stats.sim_tries,
                d2.stats.sim_fail
            );
        };
        run("same table", &a);
        let b = Table::with_bytes(bytes);
        println!("  complete reload: {}", b.load_proofs_with(&all, lo).unwrap());
        run("complete reload", &b);
        let c = Table::with_bytes(bytes);
        println!("  partial reload: {}", c.load_proofs_with(&searched, lo).unwrap());
        run("partial reload", &c);
        run("cold", &Table::with_bytes(bytes));
        let _ = std::fs::remove_file(&all);
        let _ = std::fs::remove_file(&searched);
    }
}

/// Looks for more such positions (proven, replayable into a far-stone sibling): `cargo test --release --test
/// proofs_reload -- --ignored --nocapture find_candidates`.
#[test]
#[ignore]
fn find_candidates() {
    let mut rng = Rng(2024);
    let mut found = 0;
    for g in 0..4000 {
        if found >= 12 {
            break;
        }
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 12 + (g % 14) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 || Vcf::new(20_000).with_capture_threats(false).solve(&mut p, 8).is_some() {
            continue;
        }
        let Some(r) = reload_and_replay(&p, 15_000) else { continue };
        let mv = p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
        println!("{mv} | replay in own table {}, all proofs reloaded {} {:?}, searched proofs reloaded {} {:?}", r.ok[0], r.ok[1], r.fail[1], r.ok[2], r.fail[2]);
        found += 1;
    }
}

// ---- LOADED proofs as move hints (`ProveOpts::loaded_hints`) in the tree's reply stage ----

/// The defender-to-move position whose pass position is `p`.
fn and_of(p: &Position) -> Position {
    let mut a = p.clone();
    flip_side(&mut a);
    a
}

/// Rewrites the complete format 3 file `src` as a format 2 file (key and best move of every record), so that the
/// same proofs reload with every entry tagged `LOADED`.
fn as_format2(src: &str, dst: &str) {
    let b = std::fs::read(src).unwrap();
    assert_eq!(&b[..8], b"PNPROOF\x03");
    let n = (b.len() - 8 - 8 - 16) / 15;
    let mut out = b"PNPROOF\x02".to_vec();
    for k in 0..n {
        out.extend_from_slice(&b[16 + 15 * k..16 + 15 * k + 10]);
    }
    std::fs::write(dst, out).unwrap();
}

/// The tree's job settings, with or without loaded hints.
fn tree_opts(hints: bool) -> TreeOpts {
    let mut o = TreeOpts::default();
    o.job.loaded_hints = hints;
    o
}

/// Proves `p` with the tree's job settings and saves every proof twice: a complete format 3 file (reloads as
/// replayable proofs) and the same records as format 2 (reloads tagged `LOADED`). Returns the two paths and the
/// root proof's entry.
fn hint_files(p: &Position, limit: u64, name: &str) -> (String, String, Entry) {
    let att = p.to_move;
    let a = Table::with_bytes(64 << 20);
    let mut d = Dfpn::new(&a, att, tree_opts(true).job);
    d.limit = limit;
    assert_eq!(d.solve(&mut p.clone()), Some(true), "the pass position is not proven");
    let (all, loaded) = (tmp(&format!("{name}-all.bin")), tmp(&format!("{name}-loaded.bin")));
    let s = a.save_proofs_with(&all, SaveOpts { tournament: Some(p.tournament), ..SaveOpts::default() }).unwrap();
    assert!(s.complete);
    as_format2(&all, &loaded);
    (all, loaded, a.get(table_key(p, att)).unwrap())
}

/// A fresh table holding the proofs of `path`: replayable (complete format 3) or tagged `LOADED` (format 2).
fn table_from(path: &str, tournament: bool) -> Table {
    let t = Table::with_bytes(64 << 20);
    let r = t.load_proofs_with(path, LoadOpts { tournament: Some(tournament), assume_epoch: Some(PROOF_EPOCH), ..LoadOpts::default() }).unwrap();
    assert!(r.stored > 0, "{r}");
    t
}

/// What one reply stage did: the replies proven at expansion (sorted), the replies the rules or the table proved
/// before it, the replays it ran and how many proved, whether it took the pass proof as a template.
struct Stage {
    proven: Vec<u16>,
    before: Vec<u16>,
    tries: u64,
    hits: u64,
    tpl_ok: bool,
    n: u32,
    disproved: bool,
}

/// The tree's reply stage at AND position `and` (`ptree::execute`, as the tree runs it) on table `tt`.
fn reply_stage_on(tt: &Table, and: &Position, att: u8, hints: bool) -> Stage {
    let o = tree_opts(hints);
    let width = o.job.attacker_width as u8;
    let rs = sym_replies(and);
    let before: Vec<u16> = rs
        .iter()
        .copied()
        .filter(|&r| {
            let mut q = and.clone();
            q.make(r as usize);
            matches!(prior(tt, &q, att, width), Prior::Proven(_))
        })
        .collect();
    let mut d = Dfpn::new(tt, att, o.job.clone());
    let stop = AtomicBool::new(false);
    match execute(&mut d, tt, &o, att, Input::And { pos: and.clone(), force: true, repro: false }, &stop) {
        Outcome::Replies { replies, n, cheap, disproved, tpl_ok, .. } => {
            assert_eq!(n as usize, rs.len());
            if !disproved {
                // the AND accounting the tree's validation checks: proven at expansion + explicit = replies
                assert_eq!(cheap as usize + replies.len(), n as usize, "replies not accounted for");
            }
            let open: Vec<u16> = replies.iter().map(|x| x.0).collect();
            let mut proven: Vec<u16> = rs.iter().copied().filter(|r| !open.contains(r)).collect();
            proven.sort_unstable();
            Stage { proven, before, tries: d.stats.sim_tries, hits: d.stats.sim_hits, tpl_ok, n, disproved }
        }
        _ => panic!("the reply stage did not finish"),
    }
}

/// A pass proof reloaded as `LOADED` proofs (every entry, so no holes) and replayed as move hints proves the same
/// replies in the tree's reply stage as the same proofs reloaded replayable; without loaded hints the `LOADED`
/// pass proof is no template and no reply is proven by replay.
#[test]
fn hint_replay_matches_complete() {
    let p = Position::from_moves(&moves(TEST_POS), true).unwrap();
    let att = p.to_move;
    let and = and_of(&p);
    let (all, loaded, root) = hint_files(&p, 50_000, "hint1");
    let b = table_from(&all, true);
    let c = table_from(&loaded, true);
    assert!(b.get(table_key(&p, att)).is_some_and(|e| e.pn == 0 && e.width != LOADED));
    assert!(c.get(table_key(&p, att)).is_some_and(|e| e.pn == 0 && e.width == LOADED));
    let sb = reply_stage_on(&b, &and, att, true);
    let sc = reply_stage_on(&c, &and, att, true);
    let off = reply_stage_on(&table_from(&loaded, true), &and, att, false);
    println!(
        "root proof best {}; {} replies: complete reload {} proven ({} before, {}/{} replays), LOADED with hints {} ({} before, {}/{} replays), LOADED without hints {} ({} before, {} replays)",
        root.best,
        sb.n,
        sb.proven.len(),
        sb.before.len(),
        sb.hits,
        sb.tries,
        sc.proven.len(),
        sc.before.len(),
        sc.hits,
        sc.tries,
        off.proven.len(),
        off.before.len(),
        off.tries
    );
    assert!(sb.tpl_ok && sc.tpl_ok && !off.tpl_ok);
    assert!(!sb.disproved && !sc.disproved && !off.disproved);
    assert!(sb.hits > 0 && sb.proven.len() > sb.before.len() + 10, "the complete reload's pass proof replays into too few replies");
    assert_eq!(sc.proven, sb.proven, "hint replays from LOADED proofs prove other replies than the replayable proofs");
    // no hints: the LOADED pass proof is no template, nothing is replayed, only the table's own proofs count
    assert_eq!(off.tries, 0);
    let mut before = off.before.clone();
    before.sort_unstable();
    assert_eq!(off.proven, before);
    let _ = std::fs::remove_file(&all);
    let _ = std::fs::remove_file(&loaded);
}

/// Every reply the hint replays prove (a sample by default: the 8 nearest the stones and 8 spread over the rest;
/// `HINT_CHECK_ALL=1` checks all) is re-proved by a direct df-pn search on a fresh table (300,000 MID calls), or
/// else by the zone-free checker (every legal defender move at quiet nodes, no pass proofs, no replays); none is
/// refuted.
#[test]
fn hint_replays_are_real_proofs() {
    let p = Position::from_moves(&moves(TEST_POS), true).unwrap();
    let att = p.to_move;
    let and = and_of(&p);
    let (all, loaded, _) = hint_files(&p, 50_000, "hint2");
    let c = table_from(&loaded, true);
    let s = reply_stage_on(&c, &and, att, true);
    let mut by_replay: Vec<u16> = s.proven.iter().copied().filter(|r| !s.before.contains(r)).collect();
    assert!(by_replay.len() > 10, "only {} replies proven by hint replays", by_replay.len());
    let stones = p.moves();
    let near = |r: u16| stones.iter().map(|&x| cheb(x, r as usize)).min().unwrap_or(99);
    by_replay.sort_by_key(|&r| (near(r), r));
    let sample: Vec<u16> = if std::env::var("HINT_CHECK_ALL").is_ok() {
        by_replay.clone()
    } else {
        let mut v: Vec<u16> = by_replay.iter().copied().take(8).collect();
        let rest = &by_replay[8.min(by_replay.len())..];
        let step = (rest.len() / 8).max(1);
        v.extend(rest.iter().step_by(step).take(8));
        v
    };
    let (mut direct, mut zone_free_ok) = (0, 0);
    for &r in &sample {
        let mut q = and.clone();
        q.make(r as usize);
        assert_eq!(q.winner, 0);
        let own = Table::with_bytes(64 << 20);
        let mut d = Dfpn::new(&own, att, tree_opts(false).job);
        d.limit = 300_000;
        let v = d.solve(&mut q.clone());
        if v == Some(true) {
            direct += 1;
            continue;
        }
        let own2 = Table::with_bytes(128 << 20);
        let mut z = Dfpn::new(&own2, att, zone_free());
        z.limit = 300_000;
        let w = z.solve(&mut q.clone());
        println!("{}: direct df-pn {v:?}, zone-free checker {w:?}", cell_name(r as usize));
        assert_eq!(w, Some(true), "reply {} proven by a hint replay is not re-proved", cell_name(r as usize));
        zone_free_ok += 1;
    }
    println!("{} replies proven by hint replays; {} checked: {direct} re-proved by direct df-pn, {zone_free_ok} by the zone-free checker", by_replay.len(), sample.len());
    let _ = std::fs::remove_file(&all);
    let _ = std::fs::remove_file(&loaded);
}

/// A `LOADED` pass proof whose descendants are missing (a template that fails everywhere): the reply stage gives
/// up after `giveup.0` replays (12) and leaves the rest explicit, with the accounting intact; and a reply holding
/// an every-width disproof in the table is a real disproof of the AND node even when it sorts last in the replay
/// order, past the give-up point.
#[test]
fn reply_stage_gives_up_and_accounts() {
    let p = Position::from_moves(&moves(TEST_POS), true).unwrap();
    let att = p.to_move;
    let and = and_of(&p);
    let (all, loaded, root) = hint_files(&p, 50_000, "hint3");
    assert_ne!(root.best, NOMOVE, "the pass proof is a leaf (no move to hint)");
    let e = Table::with_bytes(16 << 20);
    e.put(table_key(&p, att), Entry { width: LOADED, ..root });
    let s = reply_stage_on(&e, &and, att, true);
    println!("{} replies, {} proven at expansion ({} before), {}/{} replays", s.n, s.proven.len(), s.before.len(), s.hits, s.tries);
    assert!(s.tpl_ok && !s.disproved);
    assert_eq!(s.hits, 0, "a template with no descendants proved a reply");
    assert!(s.n as usize - s.before.len() > 12);
    assert_eq!(s.tries, 12, "the stage did not give up after 12 failed replays");
    // the reply nearest the last move: last in the far-first replay order
    let last = p.hist[p.move_count - 1] as usize;
    let rs = sym_replies(&and);
    let nearest = rs.iter().copied().filter(|r| !s.before.contains(r)).min_by_key(|&r| cheb(r as usize, last)).unwrap();
    let mut q = and.clone();
    q.make(nearest as usize);
    e.put(table_key(&q, att), Entry { pn: INF, dn: 0, best: NOMOVE, width: 255, work: 1 });
    let s2 = reply_stage_on(&e, &and, att, true);
    assert!(s2.disproved, "the real disproof of {} was not returned", cell_name(nearest as usize));
    assert_eq!(s2.tries, 0, "replays ran before the table check found the disproof");
    let _ = std::fs::remove_file(&all);
    let _ = std::fs::remove_file(&loaded);
}

/// df-pn's own pass stage: a `LOADED` pass proof is replayed against the replies with loaded hints (unless proof
/// transfer is on), and skipped without them.
#[test]
fn pass_stage_replays_loaded_hints() {
    let p = Position::from_moves(&moves(TEST_POS), true).unwrap();
    let att = p.to_move;
    let (all, loaded, _) = hint_files(&p, 50_000, "hint4");
    // (pass proofs used, replays tried, replays that proved) by a search of `limit` MID calls
    let used = |hints: bool, transfer: u8, limit: u64| {
        let c = table_from(&loaded, true);
        let mut d = Dfpn::new(&c, att, ProveOpts { loaded_hints: hints, zone_transfer: transfer, ..opts() });
        d.limit = limit;
        let mut n = and_of(&p);
        d.solve(&mut n);
        (d.stats.pass_proven, d.stats.sim_tries, d.stats.sim_hits)
    };
    // one MID call: the root's pass stage alone
    let (on, off, transfer) = (used(true, 0, 1), used(false, 0, 1), used(true, 1, 1));
    println!("one MID call: pass proofs used, replays tried, proven: hints {on:?}, no hints {off:?}, hints with transfer {transfer:?}");
    assert_eq!((on.0, off.0, transfer.0), (1, 0, 0));
    // with a budget, the hint replays prove replies
    let on = used(true, 0, 20_000);
    println!("20,000 MID calls with hints: {on:?}");
    assert!(on.2 > 0);
    let _ = std::fs::remove_file(&all);
    let _ = std::fs::remove_file(&loaded);
}
