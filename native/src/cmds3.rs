//! GPU commands and the opening explorer.
#[allow(unused_imports)]
use crate::arg;
#[allow(unused_imports)]
use pente_core::board::*;

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        #[cfg(feature = "gpu")]
        "gpu" => gpu_bench(args, threads, tournament),
        _ => crate::cmds4::run(cmd, args, threads, tournament),
    }
}

#[cfg(feature = "gpu")]
fn gpu_bench(args: &[String], threads: usize, tournament: bool) {
    use pente_core::gpu::Gpu;
    use std::time::Instant;
    use pente_core::play::Rng;
    use pente_core::rollout::rollout;
    let g = match Gpu::new() { Ok(g) => g, Err(e) => { eprintln!("GPU unavailable: {e}"); return; } };
    println!("GPU: {} ({} multiprocessors)", g.name, g.sms);
    let (regs, blocks) = g.occupancy();
    println!("kernel: {regs} registers per thread, {blocks} one-warp blocks resident per multiprocessor (hardware limit 32 warps)");
    let per: usize = arg(args, "--per", 4096);
    let sharp: f32 = arg(args, "--sharp", 1.0);
    // the 54 classes of Player 2's first reply
    let mut p = Position::new(tournament);
    p.make(CENTER);
    let mut s = pente_core::search::Searcher::new(10);
    let replies: Vec<usize> = s.root_moves(&p, true).into_iter().map(|x| x.0).collect();
    let positions: Vec<Vec<usize>> = replies.iter().map(|&r| vec![CENTER, r]).collect();
    let _ = g.rollouts(&positions[..1], 128, 1, sharp, 300, tournament).unwrap(); // warm up
    let t0 = Instant::now();
    let (res, plies) = g.rollouts(&positions, per, 12345, sharp, 300, tournament).unwrap();
    let gs = t0.elapsed().as_secs_f64();
    let n = positions.len() * per;
    println!("GPU: {n} playouts in {gs:.2} s = {:.0} playouts/s, {:.1} plies each", n as f64 / gs, plies as f64 / n as f64);
    // CPU, same policy, all threads
    let cpu_per = (per / 8).max(64);
    let t0 = Instant::now();
    let cpu: Vec<[u64; 3]> = crate::cmds2::par_map(positions.len(), threads, |i| {
        let mut q = Position::from_moves(&positions[i], tournament).unwrap();
        let mut r = Rng(i as u64 * 77 + 1);
        let mut w = [0u64; 3];
        for _ in 0..cpu_per { w[rollout(&mut q, &mut r, 300, sharp as f64) as usize] += 1; }
        w
    }, |_| {});
    let cs = t0.elapsed().as_secs_f64();
    let cn = positions.len() * cpu_per;
    println!("CPU ({threads} threads): {cn} playouts in {cs:.2} s = {:.0} playouts/s", cn as f64 / cs);
    println!("GPU speed-up over all CPU threads: {:.1}x", (n as f64 / gs) / (cn as f64 / cs));
    let mut rows: Vec<(f64, f64, usize)> = (0..positions.len()).map(|i| {
        let g2 = res[i][2] as f64 / per as f64;
        let c2 = cpu[i][2] as f64 / cpu_per as f64;
        (g2, c2, replies[i])
    }).collect();
    rows.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
    let mut maxz: f64 = 0.0;
    for (g2, c2, _) in &rows {
        let se = (g2 * (1.0 - g2) / per as f64 + c2 * (1.0 - c2) / cpu_per as f64).sqrt().max(1e-9);
        maxz = maxz.max((g2 - c2).abs() / se);
    }
    println!("largest GPU-CPU difference in P2 win rate: {maxz:.1} standard errors over {} replies", rows.len());
    println!("P2 win rate by reply (GPU playouts): best {} {:.3}, worst {} {:.3}", cell_name(rows[0].2), rows[0].0, cell_name(rows.last().unwrap().2), rows.last().unwrap().0);
}
