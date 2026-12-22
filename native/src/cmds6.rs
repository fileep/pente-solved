//! Proof-number search from the command line, and the attempt on the opening.
use crate::arg;
use crate::cmds2::par_map;
use pente_core::board::*;
use pente_core::prove::*;
use std::collections::HashMap;
use std::sync::Mutex;
use std::time::Instant;

fn opts(args: &[String]) -> ProveOpts {
    let mut o = ProveOpts::default();
    o.max_nodes = arg(args, "--nodes", o.max_nodes);
    o.attacker_width = arg(args, "--width", o.attacker_width);
    o.threat_mode = args.iter().any(|a| a == "--threat");
    if o.threat_mode {
        eprintln!("{}", pente_core::threat::VCT_ZONE_WARNING);
    }
    o.max_depth = arg(args, "--max-depth", o.max_depth);
    o.simulate = !args.iter().any(|a| a == "--no-sim");
    o.pass_proofs = !args.iter().any(|a| a == "--no-pass");
    o.progress = arg(args, "--progress", 0);
    o.pass_cost = arg(args, "--pass-cost", o.pass_cost);
    o.sim_budget = arg(args, "--sim-budget", o.sim_budget);
    o.probe_nodes = arg(args, "--probe", o.probe_nodes);
    o.no_zone = args.iter().any(|a| a == "--no-zone");
    if args.iter().any(|a| a == "--no-capture-threats") {
        o.capture_threats = false;
    } else if args.iter().any(|a| a == "--capture-threats") {
        o.capture_threats = true;
    }
    if args.iter().any(|a| a == "--no-capture-opens") {
        o.capture_opens = false;
    } else if args.iter().any(|a| a == "--capture-opens") {
        o.capture_opens = true;
    }
    o.vct_threats = arg(args, "--vct-threats", o.vct_threats);
    o
}

/// Attacker widths to try in turn: `--width N` alone, else `--widths 4,10` (the default).
fn widths(args: &[String]) -> Vec<usize> {
    if args.iter().any(|a| a == "--width") {
        return vec![arg(args, "--width", 10)];
    }
    let s: String = arg(args, "--widths", "4,10".to_string());
    s.split(',').filter_map(|x| x.trim().parse().ok()).collect()
}

/// Positions for measuring the prover: the tactical set of the tests (VCT wins that VCF does not see) and early
/// opening positions with a far defender reply.
pub fn bench_positions(n: usize) -> Vec<Position> {
    use pente_core::play::Rng;
    use pente_core::threat::{Vcf, Vct};
    let mut rng = Rng(2024);
    let mut out = Vec::new();
    for g in 0..4000 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 12 + (g % 14) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 2 || p.near[0][c] > 0 || p.move_count == 2).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.n4(3 - p.to_move) > 0 {
            continue;
        }
        // the set is fixed: selected with the threat solvers as they were (fours only, 12 VCT threats)
        let mut v = Vcf::new(20_000).with_capture_threats(false);
        if v.solve(&mut p, 8).is_some() {
            continue;
        }
        // harder than the test set: no VCT at depth 3 either, but a decent attacker position
        let mut t = Vct::new(60_000).with_options(false, 12);
        if t.solve(&mut p, 3).is_some() == (g % 2 == 0) {
            continue;
        }
        out.push(p);
    }
    out
}

fn bench(args: &[String], threads: usize) {
    let n: usize = arg(args, "--positions", 48);
    let ps = bench_positions(n);
    let o = opts(args);
    let ws = widths(args);
    let t0 = Instant::now();
    let res = par_map(
        ps.len(),
        threads,
        |i| {
            let cache: Cache = Mutex::new(HashMap::new());
            let ts = Instant::now();
            let (r, _, st) = prove_widening(&ps[i], ps[i].to_move, &o, &cache, &ws);
            (r, st, ts.elapsed().as_secs_f64())
        },
        |_| {},
    );
    let proven = res.iter().filter(|x| x.0 == Some(true)).count();
    let disproven = res.iter().filter(|x| x.0 == Some(false)).count();
    let exp: usize = res.iter().map(|x| x.1.expansions).sum();
    let nodes: usize = res.iter().map(|x| x.1.nodes).sum();
    let st: usize = res.iter().map(|x| x.1.sim_tries).sum();
    let sh: usize = res.iter().map(|x| x.1.sim_hits).sum();
    let cpu: f64 = res.iter().map(|x| x.2).sum();
    // expansions over the positions every configuration is expected to prove are the fairer cost measure
    let exp_proven: usize = res.iter().filter(|x| x.0 == Some(true)).map(|x| x.1.expansions).sum();
    println!(
        "{} positions: {proven} proven, {disproven} disproven; {exp} expansions ({exp_proven} in proven ones), {nodes} nodes; simulation {sh}/{st}; {cpu:.1} CPU-s, {:.1} s wall",
        ps.len(),
        t0.elapsed().as_secs_f64()
    );
    let flags: String = res.iter().map(|x| match x.0 { Some(true) => '1', Some(false) => '0', None => '.' }).collect();
    println!("results {flags}");
}

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    let cache: Cache = Mutex::new(HashMap::new());
    if cmd == "prove-bench" {
        return bench(args, threads);
    }
    if cmd == "prove" {
        let s: String = arg(args, "--moves", "K10".to_string());
        let mv: Vec<usize> = s.split(' ').filter(|x| !x.is_empty()).map(|x| parse_cell(x).unwrap()).collect();
        let pos = Position::from_moves(&mv, tournament).unwrap();
        let att: u8 = arg(args, "--attacker", pos.to_move);
        let t0 = Instant::now();
        let (r, p, st) = prove_widening(&pos, att, &opts(args), &cache, &widths(args));
        println!(
            "{:?} for player {att}: {:?} in {:.1} s; proof tree {} nodes; line {}",
            r,
            st,
            t0.elapsed().as_secs_f64(),
            p.proof_size(),
            p.main_line().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
        );
        return;
    }
    // the opening: after K10, every class of Player 2's reply, Player 1 to move and attacking
    let mut p0 = Position::new(tournament);
    p0.make(CENTER);
    let mut s0 = pente_core::search::Searcher::new(10);
    let mut replies: Vec<usize> = s0.root_moves(&p0, true).into_iter().map(|x| x.0).collect();
    // hardest last: far replies first (they are expected to be the easiest wins)
    replies.sort_by_key(|&r| std::cmp::Reverse(cheb(r, CENTER)));
    let o = opts(args);
    let ws = widths(args);
    let t0 = Instant::now();
    // optional: rank Player 1's second move after every reply by GPU playouts, all replies in one batch
    let root_orders: Option<Vec<Vec<u16>>> = if args.iter().any(|a| a == "--gpu") { gpu_root_order(&replies, tournament, arg(args, "--gpu-per", 2048), o.attacker_width) } else { None };
    let label = if tournament { "tournament" } else { "free" };
    eprintln!("{} replies, {label} rule, {} nodes each, {} mode", replies.len(), o.max_nodes, if o.threat_mode { "threat-space" } else { "strict (VCF zones)" });
    let res = par_map(
        replies.len(),
        threads,
        |i| {
            let pos = Position::from_moves(&[CENTER, replies[i]], tournament).unwrap();
            let ts = Instant::now();
            let mut oi = o.clone();
            if let Some(ro) = &root_orders {
                oi.root_moves = ro[i].clone();
            }
            let (r, p, st) = prove_widening(&pos, pos.to_move, &oi, &cache, &ws);
            let line: Vec<String> = p.main_line().iter().map(|&c| cell_name(c)).collect();
            eprintln!("{} (distance {}): {:?} in {:.0} s, {} nodes, proof {} nodes", cell_name(replies[i]), cheb(replies[i], CENTER), r, ts.elapsed().as_secs_f64(), st.nodes, p.proof_size());
            (r, st, p.proof_size(), line, ts.elapsed().as_secs_f64())
        },
        |_| {},
    );
    let rows: Vec<String> = res
        .iter()
        .enumerate()
        .map(|(i, (r, st, ps, line, secs))| {
            format!(
                "{{\"move\":\"{}\",\"dist\":{},\"result\":\"{}\",\"nodes\":{},\"fullWidth\":{},\"zoneNodes\":{},\"proofSize\":{},\"line\":\"{}\",\"seconds\":{:.0}}}",
                cell_name(replies[i]),
                cheb(replies[i], CENTER),
                match r { Some(true) => "P1 wins", Some(false) => "not within the restricted moves", None => "open" },
                st.nodes,
                st.full_width,
                st.zone_nodes,
                ps,
                line.join(" "),
                secs
            )
        })
        .collect();
    let proven = res.iter().filter(|x| x.0 == Some(true)).count();
    let json = format!(
        "{{\"date\":\"{}\",\"rule\":\"{label}\",\"mode\":\"{}\",\"widths\":\"{}\",\"passProofs\":{},\"gpuRoot\":{},\"nodesPerReply\":{},\"proven\":{proven},\"replies\":{},\"cacheEntries\":{},\"seconds\":{:.0},\"rows\":[{}]}}",
        crate::cmds2::today(),
        if o.threat_mode { "threat" } else { "strict" },
        ws.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(","),
        o.pass_proofs,
        root_orders.is_some(),
        o.max_nodes,
        replies.len(),
        cache.lock().unwrap().len(),
        t0.elapsed().as_secs_f64(),
        rows.join(",")
    );
    let out: String = arg(args, "--out", format!("../data/proofs-{label}.js"));
    let var = format!("PENTE_PROOFS_{}{}", label.to_uppercase(), if o.threat_mode { "_THREAT" } else { "" });
    std::fs::write(&out, format!("window.{var} = {json};\n")).unwrap();
    eprintln!("{proven}/{} replies proven won for Player 1 ({label} rule) in {:.0} s; wrote {out}", replies.len(), t0.elapsed().as_secs_f64());
}

/// Player 1's candidate second moves after each reply (legal cells within 3 of a stone), ranked by Player 1's
/// win rate in GPU playouts; the best `keep` per reply. One kernel launch covers every reply.
#[cfg(feature = "gpu")]
pub fn gpu_root_order(replies: &[usize], tournament: bool, per: usize, keep: usize) -> Option<Vec<Vec<u16>>> {
    let g = match pente_core::gpu::Gpu::new() {
        Ok(g) => g,
        Err(e) => {
            eprintln!("GPU unavailable ({e}); move ordering only");
            return None;
        }
    };
    let t0 = Instant::now();
    let t = tables();
    let mut lists: Vec<Vec<usize>> = Vec::new();
    let mut owner: Vec<(usize, usize)> = Vec::new();
    for (i, &r) in replies.iter().enumerate() {
        let p = Position::from_moves(&[CENTER, r], tournament).unwrap();
        for &c in &t.onboard {
            let c = c as usize;
            if p.is_legal(c) && (cheb(c, CENTER) <= 3 || cheb(c, r) <= 3) {
                lists.push(vec![CENTER, r, c]);
                owner.push((i, c));
            }
        }
    }
    let (res, _) = g.rollouts(&lists, per, 0xC0FFEE, 1.0, 300, tournament).ok()?;
    let mut out: Vec<Vec<(f64, u16)>> = vec![Vec::new(); replies.len()];
    for (k, &(i, c)) in owner.iter().enumerate() {
        let w = res[k];
        let n = (w[0] + w[1] + w[2]).max(1) as f64;
        out[i].push(((w[1] as f64 + 0.5 * w[0] as f64) / n, c as u16));
    }
    eprintln!("GPU ranked {} candidate positions x {per} playouts in {:.1} s", lists.len(), t0.elapsed().as_secs_f64());
    Some(
        out.into_iter()
            .map(|mut v| {
                v.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
                v.into_iter().take(keep).map(|x| x.1).collect()
            })
            .collect(),
    )
}
#[cfg(not(feature = "gpu"))]
pub fn gpu_root_order(_: &[usize], _: bool, _: usize, _: usize) -> Option<Vec<Vec<u16>>> {
    eprintln!("built without the gpu feature; move ordering only");
    None
}
