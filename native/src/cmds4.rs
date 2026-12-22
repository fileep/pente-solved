//! Game-tree building from the command line.
use crate::arg;
use pente_core::board::*;
use pente_core::search::*;
use pente_core::tree::*;
use std::time::Instant;

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        "tree" => tree_cmd(args, threads, tournament),
        _ => crate::cmds5::run(cmd, args, threads, tournament),
    }
}

/// Grows a tree with `threads` workers fed from a queue: the main thread selects leaves (virtual visits keep them
/// apart), workers expand them, and results are attached as they arrive, so slow expansions don't hold up others.
pub fn grow_parallel(tr: &mut Tree, expansions: usize, threads: usize, mut progress: impl FnMut(&Tree)) {
    use std::sync::mpsc;
    let (job_tx, job_rx) = mpsc::channel::<(u32, Position)>();
    let (res_tx, res_rx) = mpsc::channel::<(u32, Expansion)>();
    let job_rx = std::sync::Arc::new(std::sync::Mutex::new(job_rx));
    let o = tr.o.clone();
    std::thread::scope(|s| {
        for _ in 0..threads.max(1) {
            let rx = job_rx.clone();
            let tx = res_tx.clone();
            let o = o.clone();
            s.spawn(move || {
                let mut se = Searcher::new(16);
                loop {
                    let job = rx.lock().unwrap().recv();
                    let Ok((i, mut p)) = job else { break };
                    let w = if i == 0 { o.root_width } else { o.width };
                    let ex = expand_position(&mut se, &mut p, &o, w);
                    if tx.send((i, ex)).is_err() {
                        break;
                    }
                }
            });
        }
        drop(res_tx);
        let mut in_flight = 0usize;
        let mut sent = 0usize;
        let mut done = 0usize;
        let mut last = std::time::Instant::now();
        let target = threads.max(1) * 3;
        while done < expansions {
            while in_flight < target && sent < expansions {
                let b = tr.select_batch(1);
                let Some(job) = b.into_iter().next() else { break };
                job_tx.send(job).unwrap();
                in_flight += 1;
                sent += 1;
            }
            if in_flight == 0 {
                // nothing selectable this round: exhausted branches were just marked; stop once the root is
                if tr.exhausted() || sent >= expansions {
                    break;
                }
                continue;
            }
            let (i, ex) = res_rx.recv().unwrap();
            in_flight -= 1;
            done += 1;
            tr.attach(i, ex);
            tr.backup_values(i);
            if last.elapsed().as_millis() > 250 {
                last = std::time::Instant::now();
                progress(tr);
            }
        }
        while in_flight > 0 {
            let (i, ex) = res_rx.recv().unwrap();
            in_flight -= 1;
            tr.attach(i, ex);
            tr.backup_values(i);
        }
        drop(job_tx);
    });
    progress(tr);
}

fn tree_cmd(args: &[String], threads: usize, tournament: bool) {
    let n: usize = arg(args, "--expansions", 2000);
    let mut o = TreeOpts::default();
    o.width = arg(args, "--width", o.width);
    o.root_width = arg(args, "--root-width", o.root_width);
    o.probe_depth = arg(args, "--probe", o.probe_depth);
    o.probe_nodes = arg(args, "--probe-nodes", o.probe_nodes);
    o.max_depth = arg(args, "--max-depth", o.max_depth);
    let s: String = arg(args, "--moves", "K10".to_string());
    let moves: Vec<usize> = s.split(' ').filter(|x| !x.is_empty()).map(|x| parse_cell(x).unwrap()).collect();
    let load: String = arg(args, "--load", String::new());
    let mut tr = if load.is_empty() { Tree::new(&moves, tournament, o).unwrap() } else { Tree::load(&load, o).unwrap() };
    let t0 = Instant::now();
    let mut last = 0.0;
    grow_parallel(&mut tr, n, threads, |t| {
        let s = t0.elapsed().as_secs_f64();
        if s - last > 5.0 {
            last = s;
            eprintln!("{:.0} s: {} nodes, {} expansions, root {}", s, t.nodes.len(), t.expansions, score_text(t.nodes[0].val));
        }
    });
    let s = t0.elapsed().as_secs_f64();
    let save: String = arg(args, "--save", String::new());
    if !save.is_empty() {
        tr.save(&save).unwrap();
        eprintln!("saved {save}: {} nodes", tr.nodes.len());
    }
    let out: String = arg(args, "--out", String::new());
    if !out.is_empty() {
        let minv: u32 = arg(args, "--min-visits", 1);
        let data = if minv > 1 { tr.pruned(minv) } else { tr.to_compact() };
        let b64 = base64(&data);
        let rm: Vec<String> = tr.root_moves.iter().map(|m| m.to_string()).collect();
        let pv: Vec<String> = tr.pv(0, 24).iter().map(|&i| tr.nodes[i as usize].mv.to_string()).collect();
        let head = format!(
            "{{\"date\":\"{}\",\"tournament\":{},\"rootMoves\":[{}],\"nodes\":{},\"grown\":{},\"expansions\":{},\"engineNodes\":{},\"seconds\":{:.0},\"width\":{},\"probeDepth\":{},\"pv\":[{}],",
            crate::cmds2::today(), tournament, rm.join(","), data.len() / 15, tr.nodes.len(), tr.expansions, tr.engine_nodes, s, tr.o.width, tr.o.probe_depth, pv.join(",")
        );
        let var = if tr.tournament { "PENTE_TREE_BOOK" } else { "PENTE_TREE_BOOK_FREE" };
        std::fs::write(&out, format!("window.{var} = {head}\"data\":\"{b64}\"}};\n")).unwrap();
        eprintln!("wrote {out}: {} nodes, {:.1} MB", data.len() / 15, b64.len() as f64 / 1e6);
    }
    let book: String = arg(args, "--book", String::new());
    if !book.is_empty() {
        write_book(&tr, &book, arg(args, "--book-visits", 8));
    }
    let pv: Vec<String> = tr.pv(0, 16).iter().map(|&i| cell_name(tr.nodes[i as usize].mv as usize)).collect();
    let proven = tr.nodes.iter().filter(|n| n.flags & F_PROVEN != 0).count();
    let links = tr.nodes.iter().filter(|n| n.flags & F_LINK != 0).count();
    let maxd = tr.nodes.iter().map(|n| n.depth).max().unwrap_or(0);
    println!(
        "{} nodes ({} expansions) in {s:.2} s = {:.0} nodes/s, {} engine nodes; depth {maxd}; {proven} proven, {links} transpositions; root {} pv {}",
        tr.nodes.len(),
        tr.expansions,
        tr.nodes.len() as f64 / s,
        tr.engine_nodes,
        score_text(tr.nodes[0].val),
        pv.join(" ")
    );
}

pub fn base64(data: &[u8]) -> String {
    const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut s = String::with_capacity(data.len().div_ceil(3) * 4);
    for c in data.chunks(3) {
        let b = [c[0], *c.get(1).unwrap_or(&0), *c.get(2).unwrap_or(&0)];
        let n = ((b[0] as u32) << 16) | ((b[1] as u32) << 8) | b[2] as u32;
        s.push(T[(n >> 18) as usize & 63] as char);
        s.push(T[(n >> 12) as usize & 63] as char);
        s.push(if c.len() > 1 { T[(n >> 6) as usize & 63] as char } else { '=' });
        s.push(if c.len() > 2 { T[n as usize & 63] as char } else { '=' });
    }
    s
}

/// The opening book used by the strong levels (data/book.js, window.PENTE_BOOK): for every explored position with
/// at least `min_visits` visits, the tree's best move in the canonical frame, keyed like engine.js canonKey().
fn write_book(tr: &Tree, out: &str, min_visits: u32) {
    let t = tables();
    let mut entries = Vec::new();
    let mut main = Vec::new();
    for (i, n) in tr.nodes.iter().enumerate() {
        if n.flags & F_LINK != 0 || n.nch == 0 || n.visits < min_visits || (n.parent == u32::MAX && i != 0) {
            continue;
        }
        let mut best = (i32::MIN, u32::MAX);
        for k in 0..n.nch as u32 {
            let v = -tr.nodes[tr.target(n.first + k) as usize].val;
            if v > best.0 {
                best = (v, n.first + k);
            }
        }
        let pos = tr.position_of(i as u32);
        let s = pos.canon_sym();
        let m = tr.nodes[best.1 as usize].mv as usize;
        // after K10 and a reply, Player 1's best move depends on the rule: free-rule entries get their own key
        let suffix = if pos.move_count == 2 && !pos.tournament { ":free" } else { "" };
        entries.push(format!("\"{:016x}{suffix}\":{{\"m\":{},\"s\":{},\"d\":{}}}", pos.keys[s], t.sym[s][m], best.0, n.depth));
    }
    let mut i = 0u32;
    for c in tr.pv(0, 16) {
        let _ = i;
        main.push(cell_name(tr.nodes[c as usize].mv as usize));
        i = c;
    }
    let json = format!(
        "{{\"date\":\"{}\",\"tournament\":{},\"note\":\"best moves of the native opening tree, positions with {} or more visits\",\"mainLine\":\"{}\",\"entries\":{{{}}}}}",
        crate::cmds2::today(),
        tr.tournament,
        min_visits,
        tr.root_moves.iter().map(|&m| cell_name(m)).chain(main).collect::<Vec<_>>().join(" "),
        entries.join(",")
    );
    let var = if tr.tournament { "PENTE_BOOK" } else { "PENTE_BOOK_FREE" };
    std::fs::write(out, format!("window.{var} = {json};\n")).unwrap();
    eprintln!("wrote {out}: {} book positions", entries.len());
}
