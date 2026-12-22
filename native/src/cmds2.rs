//! Self-play data, evaluation tuning, matches and the level ladder.
use crate::arg;
use pente_core::board::*;
use pente_core::eval::*;
use pente_core::play::*;
use pente_core::search::*;
use std::io::Write;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        "selfplay" => selfplay(args, threads, tournament),
        "tune" => tune(args),
        "match" => match_cmd(args, threads, tournament),
        "ladder" => ladder(args, threads, tournament),
        "locality" => locality(args, threads, tournament),
        "radius" => radius(args, threads, tournament),
        _ => crate::cmds3::run(cmd, args, threads, tournament),
    }
}

/// Random but sane openings: K10, a reply within 2, a legal third move within 4 (as tools/ladder.js), seeded.
pub fn openings(n: usize, seed: u64, tournament: bool) -> Vec<Vec<usize>> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    while out.len() < n {
        let mut p = Position::new(tournament);
        p.make(CENTER);
        let r: Vec<usize> = p.legal_moves().into_iter().filter(|&c| cheb(c, CENTER) <= 2).collect();
        p.make(r[rng.below(r.len())]);
        let r: Vec<usize> = p.legal_moves().into_iter().filter(|&c| cheb(c, CENTER) <= 4).collect();
        p.make(r[rng.below(r.len())]);
        out.push(p.moves());
    }
    out
}

/// Runs `tasks` on `threads` threads, calling `f(i)`; results in order.
pub fn par_map<T: Send>(n: usize, threads: usize, f: impl Fn(usize) -> T + Sync, progress: impl Fn(usize) + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let out: Mutex<Vec<Option<T>>> = Mutex::new((0..n).map(|_| None).collect());
    std::thread::scope(|s| {
        for _ in 0..threads.max(1) {
            // deep recursive searches (df-pn) need more than the default 2 MB of stack
            std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, || {
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let r = f(i);
                    out.lock().unwrap()[i] = Some(r);
                    progress(done.fetch_add(1, Ordering::Relaxed) + 1);
                }
            }).expect("spawn worker thread");
        }
    });
    out.into_inner().unwrap().into_iter().map(|x| x.unwrap()).collect()
}

/// Self-play games for tuning: noisy searches from random openings; writes one game per line:
/// `winner reason m1 m2 ...` (cells as numbers).
fn selfplay(args: &[String], threads: usize, tournament: bool) {
    let games: usize = arg(args, "--games", 2000);
    let nodes: u64 = arg(args, "--nodes", 10_000);
    let temp: f64 = arg(args, "--temp", 25.0);
    let out: String = arg(args, "--out", "../data/selfplay.txt".to_string());
    let seed: u64 = arg(args, "--seed", 1);
    let ops = openings(games, seed, tournament);
    let p = Player::Custom { nodes, beam: 10, radius: 2, lmr: true, vcf: 6, temp };
    let t0 = Instant::now();
    let recs = par_map(
        games,
        threads,
        |i| play_game(&p, &p, &ops[i], tournament, seed * 1_000_003 + i as u64, 18, 300),
        |d| {
            if d % 200 == 0 {
                eprintln!("{d}/{games} games, {:.0} s", t0.elapsed().as_secs_f64());
            }
        },
    );
    let mut f = std::io::BufWriter::new(std::fs::File::create(&out).unwrap());
    let mut w = [0; 3];
    for r in &recs {
        w[r.winner as usize] += 1;
        let m: Vec<String> = r.moves.iter().map(|x| x.to_string()).collect();
        writeln!(f, "{} {} {}", r.winner, r.reason, m.join(" ")).unwrap();
    }
    eprintln!("{games} games in {:.0} s: P1 {} P2 {} draws {}", t0.elapsed().as_secs_f64(), w[1], w[2], w[0]);
}

/// Fits the evaluation weights to self-play results (logistic regression on quiet positions, "Texel tuning").
fn tune(args: &[String]) {
    let input: String = arg(args, "--in", "../data/selfplay.txt".to_string());
    let out: String = arg(args, "--out", "../data/weights.json".to_string());
    let iters: usize = arg(args, "--iters", 3000);
    let scale: f64 = arg(args, "--scale", 300.0);
    let text = std::fs::read_to_string(&input).unwrap();
    let mut xs: Vec<[f32; NF]> = Vec::new();
    let mut ys: Vec<f32> = Vec::new();
    for line in text.lines() {
        let v: Vec<usize> = line.split(' ').filter_map(|x| x.parse().ok()).collect();
        if v.len() < 3 {
            continue;
        }
        let winner = v[0] as u8;
        let moves = &v[2..];
        let mut pos = Position::new(true);
        for (i, &m) in moves.iter().enumerate() {
            pos.make(m);
            if pos.winner != 0 {
                break;
            }
            let quiet = pos.n4(1) == 0 && pos.n4(2) == 0;
            if i >= 4 && quiet && i + 2 < moves.len() {
                let mut f = [0.0f32; NF];
                features(&pos, &mut f);
                xs.push(f);
                ys.push(if winner == 0 { 0.5 } else if winner == pos.to_move { 1.0 } else { 0.0 });
            }
        }
    }
    eprintln!("{} positions", xs.len());
    let mut w: Vec<f64> = builtin_weights().0.iter().map(|&x| x as f64).collect();
    // fit in a scaled space: features have very different ranges, so use Adam
    let n = xs.len() as f64;
    let (mut m1, mut m2) = (vec![0.0f64; NF], vec![0.0f64; NF]);
    let lr = 2.0;
    let loss = |w: &[f64]| -> f64 {
        let mut l = 0.0;
        for (x, &y) in xs.iter().zip(&ys) {
            let e: f64 = x.iter().zip(w).map(|(&a, &b)| a as f64 * b).sum();
            let p = 1.0 / (1.0 + (-e / scale).exp());
            l -= y as f64 * p.max(1e-9).ln() + (1.0 - y as f64) * (1.0 - p).max(1e-9).ln();
        }
        l / n
    };
    eprintln!("start loss {:.5}", loss(&w));
    for it in 0..iters {
        let mut g = vec![0.0f64; NF];
        for (x, &y) in xs.iter().zip(&ys) {
            let e: f64 = x.iter().zip(&w).map(|(&a, &b)| a as f64 * b).sum();
            let p = 1.0 / (1.0 + (-e / scale).exp());
            let d = (p - y as f64) / scale;
            for k in 0..NF {
                g[k] += d * x[k] as f64;
            }
        }
        for k in 0..NF {
            let gk = g[k] / n + 1e-7 * w[k];
            m1[k] = 0.9 * m1[k] + 0.1 * gk;
            m2[k] = 0.999 * m2[k] + 0.001 * gk * gk;
            let mh = m1[k] / (1.0 - 0.9f64.powi(it as i32 + 1));
            let vh = m2[k] / (1.0 - 0.999f64.powi(it as i32 + 1));
            w[k] -= lr * mh / (vh.sqrt() + 1e-8);
        }
        if it % 500 == 0 || it + 1 == iters {
            eprintln!("iter {it} loss {:.5}", loss(&w));
        }
    }
    let wt = Weights(std::array::from_fn(|k| w[k] as f32));
    std::fs::write(&out, wt.to_json() + "\n").unwrap();
    eprintln!("wrote {out}: {}", wt.to_json());
}

fn parse_player(s: &str) -> Player {
    // random | greedy | L<n> | N<nodes>[,beam,radius,lmr(0/1),vcf,w=<file>]
    if s == "random" {
        return Player::Random;
    }
    if s == "greedy" {
        return Player::Greedy;
    }
    if let Some(l) = s.strip_prefix('L') {
        return Player::Level(l.parse().unwrap());
    }
    let v: Vec<&str> = s.trim_start_matches('N').split(',').collect();
    let g = |i: usize, d: f64| v.get(i).and_then(|x| x.parse::<f64>().ok()).unwrap_or(d);
    Player::Custom { nodes: g(0, 1e5) as u64, beam: g(1, 12.0) as usize, radius: g(2, 2.0) as usize, lmr: g(3, 1.0) != 0.0, vcf: g(4, 8.0) as i32, temp: 0.0 }
}

/// Head to head over openings with colours swapped. `--a N50000 --b N50000,12,2,0` and optional `--wa`/`--wb`
/// weight files.
fn match_cmd(args: &[String], threads: usize, tournament: bool) {
    let a = parse_player(&arg(args, "--a", "N50000".to_string()));
    let b = parse_player(&arg(args, "--b", "N50000".to_string()));
    let wa: String = arg(args, "--wa", String::new());
    let wb: String = arg(args, "--wb", String::new());
    let load = |f: &str| if f.is_empty() { builtin_weights() } else { Weights::from_json(&std::fs::read_to_string(f).unwrap()).unwrap() };
    let (wa, wb) = (load(&wa), load(&wb));
    let n: usize = arg(args, "--openings", 50);
    let ops = openings(n, arg(args, "--seed", 99), tournament);
    let t0 = Instant::now();
    let res = par_map(
        2 * n,
        threads,
        |i| {
            let a_first = i % 2 == 0;
            let op = &ops[i / 2];
            let (p1, p2, w1, w2) = if a_first { (&a, &b, &wa, &wb) } else { (&b, &a, &wb, &wa) };
            let r = play_weighted(p1, p2, w1, w2, op, tournament, i as u64 + 7);
            let a_score = match r {
                0 => 0.5,
                1 => if a_first { 1.0 } else { 0.0 },
                _ => if a_first { 0.0 } else { 1.0 },
            };
            (a_score, r)
        },
        |_| {},
    );
    let sa: f64 = res.iter().map(|x| x.0).sum();
    let p1w = res.iter().filter(|x| x.1 == 1).count();
    let p = sa / res.len() as f64;
    let elo = if p > 0.0 && p < 1.0 { -400.0 * (1.0 / p - 1.0).log10() } else { f64::NAN };
    println!(
        "A scored {sa}/{} = {:.1}% (Elo diff {:+.0} ± {:.0}); first player won {p1w}; {:.0} s",
        res.len(),
        100.0 * p,
        elo,
        800.0 / (res.len() as f64).sqrt(),
        t0.elapsed().as_secs_f64()
    );
}

pub fn play_weighted(p1: &Player, p2: &Player, w1: &Weights, w2: &Weights, opening: &[usize], tournament: bool, seed: u64) -> u8 {
    let mut pos = Position::from_moves(opening, tournament).unwrap();
    let mut s1 = Searcher::new(18);
    let mut s2 = Searcher::new(18);
    s1.w = w1.clone();
    s2.w = w2.clone();
    let mut rng = Rng(seed);
    while pos.winner == 0 && !pos.is_full() && pos.move_count < 300 {
        let c = if pos.to_move == 1 { choose(&mut s1, &mut pos, p1, &mut rng) } else { choose(&mut s2, &mut pos, p2, &mut rng) };
        pos.make(c.mv);
    }
    pos.winner
}

/// The level ladder: every level against its neighbours and against fixed anchors, Elo fitted to all games.
fn ladder(args: &[String], threads: usize, tournament: bool) {
    let per: usize = arg(args, "--openings", 12);
    let ops = openings(per, 4242, tournament);
    let names: Vec<String> = ["Random".to_string(), "Greedy".to_string()].into_iter().chain((1..=20).map(|l| l.to_string())).collect();
    let player = |i: usize| match i {
        0 => Player::Random,
        1 => Player::Greedy,
        _ => Player::Level(i - 1),
    };
    let mut pairs = Vec::new();
    for i in 2..names.len() {
        pairs.push((i, i - 1));
        if i >= 3 {
            pairs.push((i, i - 2));
        }
        for anchor in [0usize, 1, 6, 11, 16] {
            if anchor != i && anchor != i - 1 && anchor + 2 != i && (i as i32 - anchor as i32).abs() <= 8 {
                pairs.push((i, anchor));
            }
        }
    }
    pairs.sort();
    pairs.dedup();
    let tasks: Vec<(usize, usize, usize, bool)> = pairs.iter().flat_map(|&(a, b)| (0..per).flat_map(move |o| [(a, b, o, true), (a, b, o, false)])).collect();
    let t0 = Instant::now();
    let nt = tasks.len();
    eprintln!("{} pairings, {nt} games", pairs.len());
    let res = par_map(
        nt,
        threads,
        |k| {
            let (a, b, o, af) = tasks[k];
            let (pa, pb) = (player(a), player(b));
            let r = if af { play_game(&pa, &pb, &ops[o], tournament, k as u64, 18, 300) } else { play_game(&pb, &pa, &ops[o], tournament, k as u64, 18, 300) };
            let sa = match r.winner {
                0 => 0.5,
                1 => if af { 1.0 } else { 0.0 },
                _ => if af { 0.0 } else { 1.0 },
            };
            (sa, r.winner, r.reason)
        },
        |d| {
            if d % 200 == 0 {
                eprintln!("{d}/{nt} games, {:.0} s", t0.elapsed().as_secs_f64());
            }
        },
    );
    let mut agg: std::collections::BTreeMap<(usize, usize), (f64, f64)> = Default::default();
    for (k, r) in res.iter().enumerate() {
        let e = agg.entry((tasks[k].0, tasks[k].1)).or_default();
        e.0 += r.0;
        e.1 += 1.0;
    }
    let games: Vec<(usize, usize, f64, f64)> = agg.iter().map(|(&(a, b), &(s, n))| (a, b, s, n)).collect();
    let elo = fit_elo(names.len(), &games, 0);
    let decisive = res.iter().filter(|r| r.1 != 0).count();
    let p1 = res.iter().filter(|r| r.1 == 1).count();
    let fives = res.iter().filter(|r| r.2 == 1).count();
    let caps = res.iter().filter(|r| r.2 == 2).count();
    let mut json = String::from("{");
    json += &format!("\"date\":\"{}\",\"engine\":\"native\",\"gamesPerPairing\":{},\"openings\":[{}],", today(), 2 * per, ops.iter().map(|o| format!("\"{}\"", o.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "))).collect::<Vec<_>>().join(","));
    json += &format!("\"stats\":{{\"games\":{nt},\"firstPlayerWinRate\":{:.4},\"fiveWins\":{fives},\"captureWins\":{caps},\"seconds\":{:.0}}},", p1 as f64 / decisive.max(1) as f64, t0.elapsed().as_secs_f64());
    json += "\"elo\":{";
    json += &names.iter().zip(&elo).map(|(n, e)| format!("\"{n}\":{}", e.round())).collect::<Vec<_>>().join(",");
    json += "},\"pairings\":{";
    json += &agg.iter().map(|(&(a, b), &(s, n))| format!("\"{}|{}\":{{\"w\":{s},\"n\":{n}}}", names[a], names[b])).collect::<Vec<_>>().join(",");
    json += "}}";
    let out: String = arg(args, "--out", "../data/ladder.json".to_string());
    std::fs::write(&out, &json).unwrap();
    std::fs::write(out.replace(".json", ".js"), format!("window.PENTE_LADDER = {json};\n")).unwrap();
    for (n, e) in names.iter().zip(&elo) {
        println!("{n:>8} {e:6.0}");
    }
    eprintln!("{nt} games in {:.0} s", t0.elapsed().as_secs_f64());
}

pub fn today() -> String {
    let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs() as i64;
    let days = secs / 86400;
    // civil from days (Howard Hinnant)
    let z = days + 719468;
    let era = z.div_euclid(146097);
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    format!("{}-{:02}-{:02}", if m <= 2 { y + 1 } else { y }, m, d)
}

/// How far from the nearest stone do strong moves land? Plays engine games and records, for every move, the
/// Chebyshev distance to the nearest stone already on the board; then plays radius-1 against radius-2 and
/// radius-3 against radius-2 searches at equal node budgets.
fn locality(args: &[String], threads: usize, tournament: bool) {
    let games: usize = arg(args, "--games", 200);
    let nodes: u64 = arg(args, "--nodes", 100_000);
    let ops = openings(games, 777, tournament);
    // the strong player may look up to distance 3
    let p = Player::Custom { nodes, beam: 14, radius: 3, lmr: true, vcf: 8, temp: 0.0 };
    let recs = par_map(games, threads, |i| play_game(&p, &p, &ops[i], tournament, i as u64, 18, 300), |_| {});
    let mut hist = [0u64; 20];
    let mut edge = [0u64; 10];
    for r in &recs {
        let mut pos = Position::new(tournament);
        for (i, &m) in r.moves.iter().enumerate() {
            if i >= 3 {
                let d = (0..pos.n_stones).map(|k| cheb(pos.stones[k] as usize, m)).min().unwrap_or(0);
                hist[d.min(19) as usize] += 1;
                let e = col_of(m).min(row_of(m)).min(18 - col_of(m)).min(18 - row_of(m));
                edge[e.min(9) as usize] += 1;
            }
            pos.make(m);
        }
    }
    let tot: u64 = hist.iter().sum();
    println!("moves after ply 3: {tot}");
    for (d, &h) in hist.iter().enumerate().filter(|x| *x.1 > 0) {
        println!("  distance {d} from nearest stone: {h} ({:.2}%)", 100.0 * h as f64 / tot as f64);
    }
    for (e, &h) in edge.iter().enumerate() {
        println!("  {e} lines from the edge: {h} ({:.2}%)", 100.0 * h as f64 / tot as f64);
    }
    let dist: Vec<String> = hist.iter().map(|x| x.to_string()).collect();
    let edges: Vec<String> = edge.iter().map(|x| x.to_string()).collect();
    std::fs::write(
        "../data/locality.js",
        format!("window.PENTE_LOCALITY = {{\"date\":\"{}\",\"games\":{games},\"nodes\":{nodes},\"moves\":{tot},\"distance\":[{}],\"edge\":[{}]}};
", today(), dist.join(","), edges.join(",")),
    )
    .unwrap();
}

/// Candidate radius at equal node budgets: radius 1 and radius 3 each against radius 2.
fn radius(args: &[String], threads: usize, tournament: bool) {
    let nodes: u64 = arg(args, "--nodes", 50_000);
    let n: usize = arg(args, "--openings", 40);
    let ops = openings(n, 31337, tournament);
    let w = builtin_weights();
    let mut rows = Vec::new();
    for r in [1usize, 3] {
        let a = Player::Custom { nodes, beam: 12, radius: r, lmr: true, vcf: 8, temp: 0.0 };
        let b = Player::Custom { nodes, beam: 12, radius: 2, lmr: true, vcf: 8, temp: 0.0 };
        let res = par_map(2 * n, threads, |i| {
            let af = i % 2 == 0;
            let op = &ops[i / 2];
            let win = if af { play_weighted(&a, &b, &w, &w, op, tournament, i as u64) } else { play_weighted(&b, &a, &w, &w, op, tournament, i as u64) };
            match win { 0 => 0.5, 1 => if af { 1.0 } else { 0.0 }, _ => if af { 0.0 } else { 1.0 } }
        }, |_| {});
        let sc: f64 = res.iter().sum();
        println!("radius {r} vs radius 2 at {nodes} nodes: {sc}/{} = {:.1}%", res.len(), 100.0 * sc / res.len() as f64);
        rows.push(format!("{{\"radius\":{r},\"score\":{sc},\"games\":{}}}", res.len()));
    }
    std::fs::write("../data/radius.js", format!("window.PENTE_RADIUS = {{\"date\":\"{}\",\"nodes\":{nodes},\"rows\":[{}]}};
", today(), rows.join(","))).unwrap();
}
