//! `pente` command line: bench, perft, solve, selfplay, ladder, tune, explore, gpu.
#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use pente_core::board::*;
use pente_core::perft::perft;
use pente_core::play::*;
use pente_core::rollout::*;
use pente_core::search::*;
use pente_core::threat::*;
use std::io::Write;
use std::sync::Arc;
use std::time::Instant;

mod cmds;
mod cmds2;
mod cmds3;
mod cmds4;
mod cmds5;
mod cmds6;
mod cmds7;
mod cmds8;
mod cmds9;
#[cfg(feature = "certify")]
mod cmds10;

fn arg<T: std::str::FromStr>(args: &[String], k: &str, d: T) -> T {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).and_then(|v| v.parse().ok()).unwrap_or(d)
}
fn flag(args: &[String], k: &str) -> bool {
    args.iter().any(|a| a == k)
}
fn moves_arg(args: &[String]) -> Vec<usize> {
    let s: String = arg(args, "--moves", String::new());
    s.split(|c: char| c == ' ' || c == ',').filter(|x| !x.is_empty()).map(|x| parse_cell(x).expect("bad cell")).collect()
}
/// lab (G1): writes the label dump when `main` returns
#[cfg(feature = "labels")]
struct LabelsOnExit;
#[cfg(feature = "labels")]
impl Drop for LabelsOnExit {
    fn drop(&mut self) {
        pente_core::dfpn::labels::finish();
    }
}
fn threads_default() -> usize {
    std::thread::available_parallelism().map(|n| n.get()).unwrap_or(4)
}

/// Positions used by `bench` (and the browser bench, js side), mid-game from engine play.
pub const BENCH: [&str; 4] = [
    "K10 L11 K13 M12 J11 L9 L12 N13 M10",
    "K10 K11 N10 L12 M11 J10 K12 M13 N11 L10",
    "K10 L9 N12 M9 L10 M11 N9 K11 J12",
    "K10 J9 G13 L11 M12 H10 L10 G11 M10 N10",
];

fn main() {
    let args: Vec<String> = std::env::args().collect();
    // every option reads its first occurrence (`arg`): a repeated flag is ignored after the first, so say so
    for w in pente_core::hygiene::duplicate_flag_warnings(&args) {
        eprintln!("{w}");
    }
    // the hygiene gate (src/hygiene.rs): proofs files and trees loaded by a run without infinite-board options
    // must be strict (tagged, or untagged and on the strict whitelist) unless --allow-nonstrict-inputs
    pente_core::hygiene::init(&args);
    let cmd = args.get(1).map(String::as_str).unwrap_or("help");
    let threads = arg(&args, "--threads", threads_default());
    let tournament = !flag(&args, "--free");
    // --large-pages (any command): tables of 2 MB or more on large pages, when the account may lock pages in memory
    if flag(&args, "--large-pages") {
        pente_core::dfpn::set_large_pages(true);
    }
    // lab (G1): label recorder / oracle, written out when the command returns
    #[cfg(feature = "labels")]
    pente_core::dfpn::labels::init(&args);
    #[cfg(feature = "labels")]
    let _labels = LabelsOnExit;
    match cmd {
        "bench" => {
            let nodes: u64 = arg(&args, "--nodes", 2_000_000);
            let lmr = !flag(&args, "--no-lmr");
            let mut tot = 0u64;
            let t0 = Instant::now();
            for b in BENCH {
                let mv: Vec<usize> = b.split(' ').map(|x| parse_cell(x).unwrap()).collect();
                let mut pos = Position::from_moves(&mv, true).unwrap();
                let mut s = Searcher::new(20);
                let o = Opts { max_nodes: nodes, lmr, ..Default::default() };
                let r = s.search(&mut pos, &o);
                tot += r.nodes;
                println!(
                    "{b:40} best {:4} {:>9} depth {:2} nodes {:>9} {:6} ms  pv {}",
                    cell_name(r.mv.unwrap()),
                    score_text(r.score),
                    r.depth,
                    r.nodes,
                    r.ms,
                    r.lines[0].pv.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
                );
            }
            let s = t0.elapsed().as_secs_f64();
            println!("total {tot} nodes in {s:.2} s = {:.0} knodes/s (one thread)", tot as f64 / s / 1e3);
        }
        "smp" => {
            // parallel search scaling: time to reach a fixed depth
            let depth: i32 = arg(&args, "--depth", 9);
            for b in BENCH {
                let mv: Vec<usize> = b.split(' ').map(|x| parse_cell(x).unwrap()).collect();
                let pos = Position::from_moves(&mv, true).unwrap();
                for th in [1, threads] {
                    let tt = Arc::new(Tt::new(22));
                    let o = Opts { max_depth: depth, threads: th, ..Default::default() };
                    let t0 = Instant::now();
                    let r = search_parallel(&tt, &pos, &o);
                    println!("{b:40} threads {th:2} depth {} best {} {} in {:.2} s", r.depth, cell_name(r.mv.unwrap()), score_text(r.score), t0.elapsed().as_secs_f64());
                }
            }
        }
        "perft" => {
            let plies: usize = arg(&args, "--plies", 4);
            println!("ply  classes  positions  sequences  saving  seconds");
            let lv = perft(plies, tournament, threads, |l| {
                println!("{} {} {} {} {:.1}x {:.1}", l.ply, l.classes, l.positions, l.sequences, l.sequences as f64 / l.classes as f64, l.secs);
                std::io::stdout().flush().ok();
            });
            let out: String = arg(&args, "--out", String::new());
            if !out.is_empty() {
                let rows: Vec<String> = lv
                    .iter()
                    .map(|l| format!("{{\"ply\":{},\"classes\":{},\"positions\":{},\"sequences\":{}}}", l.ply, l.classes, l.positions, l.sequences))
                    .collect();
                std::fs::write(&out, format!("window.PENTE_PERFT = [{}];\n", rows.join(","))).unwrap();
            }
        }
        "keys" => {
            // canonical key after each move, for the cross-check with js/engine.js
            let mv = moves_arg(&args);
            let mut pos = Position::new(tournament);
            for m in mv {
                pos.make(m);
                println!("{} {:016x} {} {} {}", cell_name(m), pos.canon_key(), pos.captures[1], pos.captures[2], pos.winner);
            }
        }
        "solve" => {
            let mv = moves_arg(&args);
            let mut pos = Position::from_moves(&mv, tournament).unwrap();
            let t0 = Instant::now();
            let mut v = Vcf::new(arg(&args, "--nodes", 2_000_000));
            let r = v.solve(&mut pos, arg(&args, "--depth", 20));
            println!("VCF: {:?} nodes {} in {:.2}s", r.map(|l| l.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")), v.nodes, t0.elapsed().as_secs_f64());
            let t0 = Instant::now();
            let mut v = Vct::new(arg(&args, "--nodes", 2_000_000));
            let r = v.solve(&mut pos, arg(&args, "--vct", 6));
            println!("VCT: {:?} nodes {} in {:.2}s", r.map(|l| l.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")), v.nodes, t0.elapsed().as_secs_f64());
        }
        "rollouts" => {
            let n: usize = arg(&args, "--n", 200_000);
            let sharp: f64 = arg(&args, "--sharp", 1.0);
            let mv = moves_arg(&args);
            let base = Position::from_moves(if mv.is_empty() { &[CENTER] } else { &mv }, tournament).unwrap();
            let t0 = Instant::now();
            let per = n / threads;
            let res: Vec<[u64; 3]> = std::thread::scope(|s| {
                let hs: Vec<_> = (0..threads)
                    .map(|i| {
                        let mut p = base.clone();
                        s.spawn(move || {
                            let mut rng = Rng(0x1234_5678 + i as u64);
                            let mut w = [0u64; 3];
                            for _ in 0..per {
                                w[rollout(&mut p, &mut rng, 300, sharp) as usize] += 1;
                            }
                            w
                        })
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap()).collect()
            });
            let mut w = [0u64; 3];
            for r in res {
                for i in 0..3 {
                    w[i] += r[i];
                }
            }
            let s = t0.elapsed().as_secs_f64();
            let tot = (per * threads) as f64;
            println!("{} playouts in {s:.2} s = {:.0}/s on {threads} threads; P1 {:.3} P2 {:.3} draw {:.3}", tot, tot / s, w[1] as f64 / tot, w[2] as f64 / tot, w[0] as f64 / tot);
        }
        _ => cmds::run(cmd, &args, threads, tournament),
    }
}
