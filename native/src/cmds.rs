//! Longer-running commands: micro benchmarks, ladder, selfplay data, tuning, explorer.
use pente_core::board::*;
use pente_core::eval::*;
use std::time::Instant;

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        "micro" => micro(),
        _ => crate::cmds9::run(cmd, args, threads, tournament),
    }
}

fn micro() {
    let mv: Vec<usize> = crate::BENCH[0].split(' ').map(|x| parse_cell(x).unwrap()).collect();
    let mut pos = Position::from_moves(&mv, true).unwrap();
    let w = builtin_weights();
    let cells: Vec<usize> = tables().onboard.iter().map(|&c| c as usize).filter(|&c| pos.board[c] == EMPTY && pos.near[1][c] > 0).collect();
    let n = 2_000_000;
    let t0 = Instant::now();
    for i in 0..n { let c = cells[i % cells.len()]; pos.make(c); pos.undo(); }
    println!("make+undo   {:.0} ns", t0.elapsed().as_nanos() as f64 / n as f64);
    let t0 = Instant::now();
    let mut acc = 0i64;
    for _ in 0..n { acc += evaluate(&pos, &w) as i64; }
    println!("evaluate    {:.0} ns ({acc})", t0.elapsed().as_nanos() as f64 / n as f64);
    let t0 = Instant::now();
    let mut a2 = 0.0;
    for i in 0..n { a2 += move_score(&pos, cells[i % cells.len()], 1); }
    println!("move_score  {:.0} ns ({} candidates per node) {a2}", t0.elapsed().as_nanos() as f64 / n as f64, cells.len());
    let t0 = Instant::now();
    let mut a3 = 0;
    for _ in 0..n { a3 += pos.capture_threats(1) + pos.canon_sym() as i32; }
    println!("cap threats+canon {:.0} ns {a3}", t0.elapsed().as_nanos() as f64 / n as f64);
}
