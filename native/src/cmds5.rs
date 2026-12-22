//! The opening study: every symmetry class of Player 2's first reply, measured three ways.
use crate::arg;
use crate::cmds2::par_map;
use pente_core::board::*;
use pente_core::play::*;
use pente_core::search::*;
use std::time::Instant;

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        "openings" => openings(args, threads, tournament),
        "prove" | "prove-opening" | "prove-bench" => crate::cmds6::run(cmd, args, threads, tournament),
        "dfpn" | "dfpn-bench" | "dfpn-bench2" | "dfpn-opening" => {
            crate::cmds7::run(cmd, args, threads, tournament);
            gomoku_summary();
        }
        "dfpn-tree" => {
            crate::cmds8::run(cmd, args, threads, tournament);
            gomoku_summary();
        }
        _ => println!(
            "pente <bench|smp|micro|perft|keys|solve|rollouts|selfplay|tune|match|ladder|locality|tree|openings|gpu> [options]"
        ),
    }
}

/// Gomoku mode's counters (pente_core::gomoku), when it ran.
fn gomoku_summary() {
    use std::sync::atomic::Ordering::Relaxed;
    if pente_core::gomoku::COUNTS.iter().any(|c| c.load(Relaxed) > 0) {
        println!("{}", pente_core::gomoku::summary());
    }
}

/// For each class of Player 2's reply to K10: a deep search score, engine self-play results (games between noisy
/// searches, colours fixed by the opening) and, with the gpu feature, heuristic playouts on the GPU. Writes
/// data/openings.js and data/openings.json.
fn openings(args: &[String], threads: usize, tournament: bool) {
    let deep: u64 = arg(args, "--deep", 3_000_000);
    let games: usize = arg(args, "--games", 60);
    let game_nodes: u64 = arg(args, "--game-nodes", 20_000);
    let playouts: usize = arg(args, "--playouts", 50_000);
    let mut p = Position::new(tournament);
    p.make(CENTER);
    let mut s0 = Searcher::new(10);
    let replies: Vec<usize> = s0.root_moves(&p, true).into_iter().map(|x| x.0).collect();
    let n = replies.len();
    let t0 = Instant::now();
    eprintln!("{n} reply classes: deep search {deep} nodes each");
    let deep_res = par_map(
        n,
        threads,
        |i| {
            let mut pos = Position::from_moves(&[CENTER, replies[i]], tournament).unwrap();
            let mut s = Searcher::new(21);
            let r = s.search(&mut pos, &Opts { max_nodes: deep, beam: 14, ..Default::default() });
            (r.score, r.mv.unwrap_or(0), r.depth, r.lines[0].pv.clone())
        },
        |_| {},
    );
    eprintln!("deep searches done in {:.0} s; self-play {games} games per reply at {game_nodes} nodes", t0.elapsed().as_secs_f64());
    let pl = Player::Custom { nodes: game_nodes, beam: 12, radius: 2, lmr: true, vcf: 8, temp: 12.0 };
    let tasks: Vec<(usize, usize)> = (0..n).flat_map(|i| (0..games).map(move |g| (i, g))).collect();
    let sp = par_map(
        tasks.len(),
        threads,
        |k| {
            let (i, g) = tasks[k];
            let r = play_game(&pl, &pl, &[CENTER, replies[i]], tournament, (i * 7919 + g) as u64 + 3, 18, 300);
            (i, r.winner, r.moves.len())
        },
        |d| {
            if d % 500 == 0 {
                eprintln!("{d}/{} games", tasks.len());
            }
        },
    );
    let mut sp_w = vec![[0u32; 3]; n];
    let mut sp_len = vec![0usize; n];
    for (i, w, l) in sp {
        sp_w[i][w as usize] += 1;
        sp_len[i] += l;
    }
    #[allow(unused_mut)]
    let mut gpu_w: Option<Vec<[u32; 3]>> = None;
    #[cfg(feature = "gpu")]
    {
        if let Ok(g) = pente_core::gpu::Gpu::new() {
            let positions: Vec<Vec<usize>> = replies.iter().map(|&r| vec![CENTER, r]).collect();
            let mut acc = vec![[0u32; 3]; n];
            let chunk = 4096;
            let mut done = 0;
            let tg = Instant::now();
            while done < playouts {
                let (r, _) = g.rollouts(&positions, chunk.min(playouts - done), 777 + done as u64, 1.0, 300, tournament).unwrap();
                for i in 0..n {
                    for k in 0..3 {
                        acc[i][k] += r[i][k];
                    }
                }
                done += chunk;
            }
            eprintln!("GPU: {} playouts in {:.1} s", n * playouts, tg.elapsed().as_secs_f64());
            gpu_w = Some(acc);
        }
    }
    let mut rows = Vec::new();
    for i in 0..n {
        let (score, best, depth, pv) = &deep_res[i];
        let d = cheb(replies[i], CENTER);
        let e = col_of(replies[i]).min(row_of(replies[i])).min(18 - col_of(replies[i])).min(18 - row_of(replies[i]));
        let spn = (sp_w[i][1] + sp_w[i][2] + sp_w[i][0]) as f64;
        let gp = gpu_w.as_ref().map(|g| {
            let t = (g[i][0] + g[i][1] + g[i][2]) as f64;
            format!("{:.4}", g[i][1] as f64 / t)
        });
        rows.push((
            *score,
            format!(
                "{{\"move\":\"{}\",\"dist\":{d},\"edge\":{e},\"p2score\":{},\"best\":\"{}\",\"depth\":{depth},\"pv\":\"{}\",\"selfplayP1\":{:.4},\"selfplayGames\":{},\"avgLength\":{:.1},\"playoutP1\":{}}}",
                cell_name(replies[i]),
                -score,
                cell_name(*best),
                pv.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" "),
                (sp_w[i][1] as f64 + 0.5 * sp_w[i][0] as f64) / spn,
                spn,
                sp_len[i] as f64 / spn,
                gp.unwrap_or("null".into())
            ),
        ));
    }
    rows.sort_by_key(|r| r.0);
    let json = format!(
        "{{\"date\":\"{}\",\"tournament\":{tournament},\"deepNodes\":{deep},\"games\":{games},\"gameNodes\":{game_nodes},\"playouts\":{},\"seconds\":{:.0},\"rows\":[{}]}}",
        crate::cmds2::today(),
        if gpu_w.is_some() { playouts } else { 0 },
        t0.elapsed().as_secs_f64(),
        rows.iter().map(|r| r.1.clone()).collect::<Vec<_>>().join(",")
    );
    let (file, var) = if tournament { ("openings", "PENTE_OPENINGS") } else { ("openings-free", "PENTE_OPENINGS_FREE") };
    std::fs::write(format!("../data/{file}.json"), &json).unwrap();
    std::fs::write(format!("../data/{file}.js"), format!("window.{var} = {json};\n")).unwrap();
    for r in &rows {
        println!("{}", r.1);
    }
    eprintln!("done in {:.0} s", t0.elapsed().as_secs_f64());
}
