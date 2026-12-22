//! The playout ranking service behind df-pn's `--gpu-order` (rank.rs): results do not depend on batching or on
//! which thread asked first, the GPU's set-up encoding plays exactly like the move list it replaces, positions
//! reached by a pass are played with the right side to move, a wait ends when the search stops, and proofs found
//! with the ordering hold against an independent zone-free checker (tournament rule and sort mode; free rule and
//! split mode on the quiet bench).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::prove::*;
use pente_core::rank::*;
use pente_core::threat::*;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Random middle-game positions (free rule, no winner), some with captures.
fn positions(n: usize, seed: u64) -> Vec<Position> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    while out.len() < n {
        let mut p = Position::new(false);
        let target = 6 + rng.below(20);
        while p.winner == 0 && p.move_count < target {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[1][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner == 0 && p.winning_move(p.to_move).is_none() {
            out.push(p);
        }
    }
    out
}

fn cands(p: &Position, k: usize) -> Vec<usize> {
    let mut v: Vec<(f64, usize)> = p.legal_moves().into_iter().filter(|&c| p.near[1][c] > 0).map(|c| (pente_core::eval::move_score(p, c, p.to_move), c)).collect();
    v.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    v.into_iter().take(k).map(|x| x.1).collect()
}

fn cfg(playouts: usize) -> RankConfig {
    RankConfig { playouts, tournament: false, cpu_threads: 2, ..Default::default() }
}

/// A child's counts are the same whether it was asked alone, in a batch with others, or by another service.
fn batch_independent(gpu: bool) -> Option<String> {
    let ps = positions(6, 5);
    let (a, why) = Ranker::start(cfg(64), gpu);
    if gpu && why.is_some() {
        return None;
    }
    let (b, _) = Ranker::start(cfg(64), gpu);
    let w = Duration::from_secs(120);
    // service a: one position at a time; service b: all positions from several threads at once
    let alone: Vec<Vec<[u32; 3]>> = ps.iter().map(|p| a.rank(&mut p.clone(), &cands(p, 12), w).unwrap()).collect();
    let together: Vec<Vec<[u32; 3]>> = std::thread::scope(|s| {
        let hs: Vec<_> = ps.iter().map(|p| { let b = &b; s.spawn(move || b.rank(&mut p.clone(), &cands(p, 12), w).unwrap()) }).collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    assert_eq!(alone, together, "{}: results depend on batching", a.backend);
    // asked again: from the cache, unchanged
    for (p, r) in ps.iter().zip(&alone) {
        assert_eq!(&a.rank(&mut p.clone(), &cands(p, 12), w).unwrap(), r);
    }
    // rank() makes and takes back each candidate on the caller's position (df-pn's own): it must come back as it was
    for p in &ps {
        let mut q = p.clone();
        b.rank(&mut q, &cands(p, 12), w).unwrap();
        let same = q.board == p.board && q.keys == p.keys && q.captures == p.captures && q.near == p.near && q.cnt == p.cnt;
        assert!(same && q.to_move == p.to_move && q.move_count == p.move_count && q.n_stones == p.n_stones, "rank() changed the position");
    }
    for r in alone.iter().flatten() {
        assert_eq!(r[0] + r[1] + r[2], 64);
    }
    Some(a.summary())
}

#[test]
fn cpu_ranker_is_batch_independent() {
    println!("{}", batch_independent(false).unwrap());
}

#[test]
fn gpu_ranker_is_batch_independent() {
    match batch_independent(true) {
        Some(s) => println!("{s}"),
        None => println!("no usable GPU: skipped"),
    }
}

/// A move that wins at once counts as all games won; moves that ignore a four lose every game, and the hook
/// moves the block ahead of them.
#[test]
fn wins_and_forced_blocks_rank_first() {
    let (r, _) = Ranker::start(cfg(32), false);
    let w = Duration::from_secs(60);
    // Player 1: four in a row K10..N10 open at J10 and O10, Player 1 to move
    let mut p = Position::from_moves(&[CENTER], false).unwrap();
    for (two, one) in [("K3", "L10"), ("C3", "M10"), ("C17", "N10")] {
        p.make(parse_cell(two).unwrap());
        p.make(parse_cell(one).unwrap());
    }
    p.make(parse_cell("R17").unwrap());
    assert_eq!(p.to_move, 1);
    assert_eq!(r.rank(&mut p, &[parse_cell("O10").unwrap()], w).unwrap(), vec![[0, 32, 0]]);
    // Player 2: four B3..B6, closed at B2 by Player 1: Player 1 must play B7
    let mv: Vec<usize> = "K10 B3 B2 B4 L10 B5 M12 B6".split(' ').map(|c| parse_cell(c).unwrap()).collect();
    let mut p = Position::from_moves(&mv, false).unwrap();
    assert_eq!((p.to_move, p.n4(2)), (1, 1));
    let mut hook = RankHook::new(r, 99, Duration::from_secs(60), 0);
    let mut cs: Vec<(usize, f64)> = ["K12", "L12", "B7"].iter().map(|c| (parse_cell(c).unwrap(), 0.0)).collect();
    hook.reorder(&mut p, &mut cs, 2, None, None);
    assert_eq!(cell_name(cs[0].0), "B7");
    assert_eq!((hook.stats.asked, hook.stats.changed, hook.stats.entered), (1, 1, 1));
    // split mode: the first `split` candidates (df-pn's hidden-threat checks) stay the same set
    hook.mode = 2;
    hook.split = 2;
    let mut cs: Vec<(usize, f64)> = ["K12", "L12", "N12", "B7"].iter().map(|c| (parse_cell(c).unwrap(), 0.0)).collect();
    hook.reorder(&mut p, &mut cs, 3, None, None);
    let names: Vec<String> = cs.iter().map(|x| cell_name(x.0)).collect();
    assert_eq!(names[2], "B7", "{names:?}");
    let mut first: Vec<&str> = names[..2].iter().map(|s| s.as_str()).collect();
    first.sort();
    assert_eq!(first, ["K12", "L12"]);
}

#[cfg(feature = "gpu")]
mod gpu {
    use super::*;
    use pente_core::gpu::{Gpu, encode_position};

    /// The set-up encoding (every stone, side to move, captures) plays exactly as the move list from the empty
    /// board: the same counts and plies, game for game, with the same seeds.
    #[test]
    fn encoding_plays_like_the_move_list() {
        let g = match Gpu::new() {
            Ok(g) => g,
            Err(e) => {
                println!("no usable GPU ({e}): skipped");
                return;
            }
        };
        let ps: Vec<Position> = positions(200, 11).into_iter().filter(|p| p.move_count >= 3).collect();
        let caps = ps.iter().filter(|p| p.captures[1] + p.captures[2] > 0).count();
        assert!(caps >= 3, "want positions with captures, got {caps}");
        let lists: Vec<Vec<u16>> = ps.iter().map(|p| p.moves().iter().map(|&c| c as u16).collect()).collect();
        let enc: Vec<Vec<u16>> = ps.iter().map(encode_position).collect();
        let seeds: Vec<u64> = (0..ps.len() as u64).map(|i| 0x1234_5678_9abc ^ (i * 0x9E37_79B9)).collect();
        let a = g.rollouts_seeded(&lists, 256, &seeds, 1.0, 300, false).unwrap();
        let b = g.rollouts_seeded(&enc, 256, &seeds, 1.0, 300, false).unwrap();
        assert_eq!(a, b, "set-up encoding differs from the move list");
        println!("{} positions ({caps} with captures): identical, {} plies", ps.len(), a.1);
    }

    /// A position reached by a pass (`flip_side`) is played with the side that is to move: GPU win rates match
    /// the CPU's (same policy, `rollout::rollout`) within noise, for both sides to move.
    #[test]
    fn pass_positions_play_the_side_to_move() {
        let g = match Gpu::new() {
            Ok(g) => g,
            Err(e) => {
                println!("no usable GPU ({e}): skipped");
                return;
            }
        };
        let n = 4096;
        let mut checked = 0;
        for mut p in positions(30, 23) {
            for flip in [false, true] {
                if flip {
                    flip_side(&mut p);
                }
                if p.winning_move(p.to_move).is_some() {
                    continue;
                }
                let (r, _) = g.rollouts_seeded(&[encode_position(&p)], n, &[77], 1.0, 300, false).unwrap();
                let gw = (r[0][p.to_move as usize] as f64 + 0.5 * r[0][0] as f64) / n as f64;
                let mut rng = Rng(99);
                let mut w = [0u32; 3];
                for _ in 0..n {
                    w[pente_core::rollout::rollout(&mut p, &mut rng, 300, 1.0) as usize] += 1;
                }
                let cw = (w[p.to_move as usize] as f64 + 0.5 * w[0] as f64) / n as f64;
                // two estimates of 4096 games: standard deviation of the difference at most 0.011
                assert!((gw - cw).abs() < 0.06, "flip {flip}: GPU {gw:.3} CPU {cw:.3} for the side to move");
                checked += 1;
            }
        }
        println!("{checked} positions agree");
    }
}

/// A wait ends at once when the asking search is told to stop, and soon after its deadline: the node keeps the
/// static order instead of sitting out the rest of `--gpu-wait-ms`.
#[test]
fn wait_ends_at_stop_and_deadline() {
    // CPU playouts, many per child: each batch takes a good fraction of a second
    let (r, _) = Ranker::start(RankConfig { playouts: 20_000, tournament: false, cpu_threads: 1, ..Default::default() }, false);
    let ps = positions(2, 7);
    let t = Instant::now();
    let stop = AtomicBool::new(true);
    assert!(r.rank_until(&mut ps[0].clone(), &cands(&ps[0], 1), Duration::from_secs(60), Some(&stop), None).is_none());
    let deadline = Some(Instant::now() + Duration::from_millis(50));
    assert!(r.rank_until(&mut ps[1].clone(), &cands(&ps[1], 1), Duration::from_secs(60), None, deadline).is_none());
    let s = r.summary();
    assert!(t.elapsed() < Duration::from_secs(2), "waits took {:?}: {s}", t.elapsed());
    assert!(s.contains(" 2 waits abandoned"), "{s}");
}

fn sound_threads() -> usize {
    std::env::var("PENTE_TEST_THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(3)
}

/// How many proofs a soundness test checks (`PENTE_GPU_SOUND_PROOFS`, else `default`).
fn sound_proofs(default: usize) -> usize {
    std::env::var("PENTE_GPU_SOUND_PROOFS").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// One independent checker: a df-pn search with zones off (`no_zone`: every quiet defender node full width) and
/// fours-only continuous fours (no capture threats: the tests' checkers do not share the searched solver),
/// within `limit` MID calls. `rank`: the playout ordering for its attacker moves, or None for the static order.
/// Which attacker moves a search tries never affects soundness, so an ordered checker is as independent of the
/// zones as a static one; it only finds wins the static order misses.
struct Checker {
    name: &'static str,
    o: ProveOpts,
    limit: u64,
    rank: Option<RankHook>,
}

/// Every legal defender reply at `p` (the attacker `att` has just played a proof's first move) must still be a
/// win for the attacker: at once, by continuous fours, or by one of the `checkers`, tried in turn (each thread
/// gives each checker a table of its own). Returns how many replies each checker confirmed (the first entry:
/// at once or by continuous fours) and how many none did; every open reply is printed.
fn check_replies(p: &Position, att: u8, checkers: &[Checker], what: &str) -> (Vec<usize>, usize) {
    let rs = p.legal_moves();
    let by: Vec<AtomicUsize> = (0..=checkers.len()).map(|_| AtomicUsize::new(0)).collect();
    let open = AtomicUsize::new(0);
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..sound_threads() {
            s.spawn(|| {
                let own: Vec<Table> = checkers.iter().map(|_| Table::with_bytes(64 << 20)).collect();
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= rs.len() {
                        break;
                    }
                    let mut q = p.clone();
                    q.make(rs[k]);
                    assert!(q.winner != 3 - att, "{what}: reply {} wins for the defender", cell_name(rs[k]));
                    let who = if q.winner == att || q.winning_move(att).is_some() || Vcf::new(100_000).with_capture_threats(false).solve(&mut q, 10).is_some() {
                        Some(0)
                    } else {
                        checkers.iter().zip(&own).position(|(ch, tt)| {
                            let mut c = Dfpn::new(tt, att, ch.o.clone());
                            c.limit = ch.limit;
                            c.rank = ch.rank.clone();
                            c.solve(&mut q) == Some(true)
                        }).map(|i| i + 1)
                    };
                    match who {
                        Some(i) => {
                            by[i].fetch_add(1, Ordering::Relaxed);
                        }
                        None => {
                            open.fetch_add(1, Ordering::Relaxed);
                            println!("{what}: reply {} not confirmed by any checker", cell_name(rs[k]));
                        }
                    }
                    let n = done.fetch_add(1, Ordering::Relaxed) + 1;
                    if n % 50 == 0 {
                        println!("{what}: {n} of {} replies checked, {} open", rs.len(), open.load(Ordering::Relaxed));
                    }
                }
            });
        }
    });
    let by: Vec<usize> = by.into_iter().map(|x| x.into_inner()).collect();
    println!(
        "{what}: {} replies: {} at once or by continuous fours, {}; {} open",
        rs.len(),
        by[0],
        checkers.iter().zip(&by[1..]).map(|(c, n)| format!("{n} by {}", c.name)).collect::<Vec<_>>().join(", "),
        open.load(Ordering::Relaxed)
    );
    (by, open.into_inner())
}

/// Proofs found with the playout ordering (every attacker node reordered, by playout score alone; GPU playouts
/// when there is a GPU, else CPU ones) are checked as in tests/dfpn_sound.rs: every legal defender reply to the
/// proof's first move must still be a win, by continuous fours or by the strict zone-free checker (zones, pass
/// proofs and replays off), else with 10 times its budget. Tournament rule, random positions, width 4.
#[test]
#[ignore] // about 13 minutes on 3 threads: cargo test --release --features gpu --test gpu_rank -- --ignored --nocapture ordered
fn ordered_proofs_survive_every_reply() {
    let tt = Table::with_bytes(256 << 20);
    let (ranker, _) = Ranker::start(RankConfig { playouts: 32, tournament: true, ..Default::default() }, true);
    let mut rng = Rng(91);
    let (mut proofs, mut replies, mut tried, mut open) = (0, 0, 0, 0);
    let want = sound_proofs(2);
    let o2 = ProveOpts { attacker_width: 8, max_depth: 60, pass_proofs: false, simulate: false, no_zone: true, probe_nodes: 5000, capture_threats: false, capture_opens: false, ..Default::default() };
    let checkers = [
        Checker { name: "the strict checker", o: o2.clone(), limit: 100_000, rank: None },
        Checker { name: "the strict checker with 10 times the budget", o: o2, limit: 1_000_000, rank: None },
    ];
    for g in 0..800 {
        if proofs >= want {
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
        tried += 1;
        let o = ProveOpts { attacker_width: 4, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() };
        let mut d = Dfpn::new(&tt, p.to_move, o);
        d.limit = 60_000;
        d.rank = Some(RankHook::new(ranker.clone(), 99, Duration::from_secs(600), 0));
        if d.solve(&mut p) != Some(true) || d.rank.as_ref().unwrap().stats.changed == 0 {
            continue;
        }
        let Some(&first) = d.main_line(&p, 1).first() else { continue };
        proofs += 1;
        p.make(first);
        let att = 3 - p.to_move;
        replies += p.legal_moves().len();
        open += check_replies(&p, att, &checkers, &format!("game {g}")).1;
    }
    println!("{proofs} proofs with playout ordering (of {tried} positions tried); {replies} defender replies to their first move, {open} open; {}", ranker.summary());
    assert!(proofs > 0);
    assert_eq!(open, 0, "replies no zone-free checker could confirm");
}

/// The same check under the free rule, on the quiet positions of `dfpn-bench2 --free` (data/bench2.txt), with the
/// configuration `--gpu-order` runs by default there: split mode around df-pn's 8 hidden-threat candidates,
/// attacker nodes within 7 plies of the root, 128 playouts, width 10, widening 5, 300k MID calls. The positions
/// only the ordering proves (2 and 31) come first; up to `PENTE_GPU_SOUND_PROOFS` (2) proofs are checked.
///
/// Most replies lose to continuous fours at once. The few that do not are each a new quiet win to find, which the
/// strict checker (no pass proofs) often cannot do in reasonable time. So the checkers here keep pass proofs and
/// replays (each replay plays its moves out on the real board) and switch off only the zones, which decide which
/// defender moves are skipped; the strict checker comes last. Each gets the playout ordering first: the static
/// order cannot find some of these wins at all (position 2, reply L8 after H11: open at 300k MID calls with zones
/// and at 2.2M strict; with the ordering 2,503 with zones and 125,512 strict). Positions 2 and 31: 700 replies,
/// all confirmed. With 6 proofs (positions 1, 4, 5 and 6 too), 4 of 2,099 replies stay beyond these checkers'
/// budgets; the zone engine proves each of them with the static order as well (docs/solving-strategies.md).
#[test]
#[ignore] // about a minute on 3 threads (2 proofs): cargo test --release --features gpu --test gpu_rank -- --ignored --nocapture quiet
fn quiet_ordered_proofs_survive_every_reply() {
    let Ok(text) = std::fs::read_to_string("../data/bench2.txt") else { return };
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).take(32).collect();
    let (ranker, _) = Ranker::start(RankConfig { tournament: false, ..Default::default() }, true);
    let hook = || {
        let mut h = RankHook::new(ranker.clone(), 7, Duration::from_secs(600), 2);
        h.split = 8;
        h
    };
    let o = ProveOpts { attacker_width: 10, widen_step: 5, hidden_cands: 8, max_depth: 60, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() };
    let zone_free = ProveOpts { no_zone: true, capture_threats: false, capture_opens: false, ..o.clone() };
    let strict = ProveOpts { pass_proofs: false, simulate: false, ..zone_free.clone() };
    let checkers = [
        Checker { name: "the zone-free checker, ordered", o: zone_free.clone(), limit: 200_000, rank: Some(hook()) },
        Checker { name: "the zone-free checker, static order", o: zone_free, limit: 200_000, rank: None },
        Checker { name: "the strict checker, ordered", o: strict, limit: 300_000, rank: Some(hook()) },
    ];
    let order: Vec<usize> = [2, 31].into_iter().chain((0..lines.len()).filter(|&i| i != 2 && i != 31)).filter(|&i| i < lines.len()).collect();
    let (mut proofs, mut replies, mut open) = (0, 0, 0);
    let want = sound_proofs(2);
    for i in order {
        if proofs >= want {
            break;
        }
        let mv: Vec<usize> = lines[i].split(' ').filter_map(parse_cell).collect();
        let Ok(mut p) = Position::from_moves(&mv, false) else { continue };
        let tt = Table::with_bytes(384 << 20);
        let mut d = Dfpn::new(&tt, p.to_move, o.clone());
        d.limit = 300_000;
        d.rank = Some(hook());
        let t = Instant::now();
        let r = d.solve(&mut p);
        let st = d.rank.as_ref().unwrap().stats.clone();
        println!("position {i} ({}): {r:?} in {:.1} s, {} MID calls, {} nodes ordered ({} changed)", lines[i], t.elapsed().as_secs_f64(), d.stats.mid_calls, st.asked, st.changed);
        if r != Some(true) || st.changed == 0 {
            continue;
        }
        let Some(&first) = d.main_line(&p, 1).first() else { continue };
        proofs += 1;
        p.make(first);
        let att = 3 - p.to_move;
        replies += p.legal_moves().len();
        let t = Instant::now();
        open += check_replies(&p, att, &checkers, &format!("position {i}, first move {}", cell_name(first))).1;
        println!("position {i}: checked in {:.1} s", t.elapsed().as_secs_f64());
    }
    println!("{proofs} quiet proofs with playout ordering (free rule, split mode); {replies} defender replies to their first move, {open} open; {}", ranker.summary());
    assert!(proofs > 0);
    assert_eq!(open, 0, "replies no zone-free checker could confirm");
}
