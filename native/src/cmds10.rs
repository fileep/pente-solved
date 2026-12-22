//! `pente certify`: writes a proof certificate (docs/lab/cert-format.md) that Player 1 wins after `--root`, walking
//! the real board and using strict proofs files only as Player 1 move hints (`pente_core::certify`).
//!
//! ```text
//! pente certify --free --root K10,N10[,...] [--proofs A.bin,B.bin] --out CERT|-
//!    [--no-check] [--holes FILE (CERT.holes)] [--stats FILE (CERT.json)]
//!    [--vcf-nodes 100000] [--vcf-depth 20] [--vcf-bits 20] [--hint-first] [--no-forced] [--no-fail-fast]
//!    [--repair-nodes 100000 (0 = census, no repairs)] [--repair-total 20000000] [--repair-gb 0.25]
//!    [--max-depth 200 (at most 399)] [--max-bytes 4G (written + held in memory)] [--seconds S]
//!    [--anchor-min 1024] [--anchor-plays 20000]
//!    [--no-share] [--no-sym] [--memo-mb 64] [--no-templates] [--template-max 4096] [--p1-tries 1] [--no-shadow]
//!    [--repair-seed: load the --proofs files into the repair table too (give --repair-gb about 50 bytes per record);
//!    --no-near: do not reuse the moves of positions that differ in one far stone]
//!    [--assume FILE: move lists (one a line) that other certificates prove; --proofs @FILE: a list, one path a line]
//!    [--passes: rules 2, Player 2 may also pass (docs/lab/rules-signoff.md)]
//!    [--no-compact]
//!    [--allow-nonstrict-inputs] [--strict-whitelist FILE] [--load-proofs-uncertified] [--hash-inputs]
//! ```
//! Exit codes: 0 written, no holes, and the re-read file ACCEPTED by the in-process checker unconditionally (no
//! assumptions) for exactly the requested root (advisory: the official verdict is the standalone `certcheck check`);
//! 1 holes, REJECTED, accepted only given assumptions, or accepted for another root; 2 usage error or a refused
//! input; 3 written with no holes but not checked (`--no-check`, or `--out -`).
use crate::{arg, flag};
use pente_core::board::*;
use pente_core::certify::{EmitOpts, certify, hole_line, load_hints, stats_json};
use std::io::Write;

fn usage(msg: &str) -> ! {
    eprintln!("certify: {msg}");
    eprintln!("usage: pente certify --free --root K10,N10[,...] [--proofs A.bin,B.bin] --out CERT|- [options: see native/src/cmds10.rs]");
    std::process::exit(2);
}

fn size_arg(args: &[String], k: &str, d: u64) -> u64 {
    let s: String = arg(args, k, String::new());
    if s.is_empty() {
        return d;
    }
    let (num, mul) = match s.chars().last() {
        Some('G') | Some('g') => (&s[..s.len() - 1], 1u64 << 30),
        Some('M') | Some('m') => (&s[..s.len() - 1], 1u64 << 20),
        Some('K') | Some('k') => (&s[..s.len() - 1], 1u64 << 10),
        _ => (s.as_str(), 1),
    };
    num.parse::<f64>().map(|v| (v * mul as f64) as u64).unwrap_or_else(|_| usage(&format!("bad size {k} {s}")))
}

fn json_str(s: &str) -> String {
    format!("{s:?}")
}

/// Compacts `path` when some anchor is unreachable (written to PATH.c, then renamed over PATH): Some(report), or
/// None when nothing is dropped (the file is untouched).
fn compact_in_place(path: &str) -> Result<Option<certcheck::compact::CompactReport>, String> {
    use certcheck::compact::{plan, rewrite};
    let open = |p: &str| std::fs::File::open(p).map(|f| std::io::BufReader::with_capacity(1 << 20, f)).map_err(|e| format!("{p}: {e}"));
    let pl = plan(open(path)?)?;
    if pl.report.dropped() == 0 {
        return Ok(None);
    }
    let tmp = format!("{path}.c");
    let f = std::fs::File::create(&tmp).map_err(|e| format!("{tmp}: {e}"))?;
    let r = rewrite(open(path)?, std::io::BufWriter::with_capacity(1 << 20, f), &pl)?;
    std::fs::rename(&tmp, path).map_err(|e| format!("cannot rename {tmp} to {path}: {e}"))?;
    Ok(Some(r))
}

pub fn run(args: &[String]) {
    if let Err(e) = pente_core::hygiene::refuse_ib_flags(args) {
        eprintln!("certify {e}");
        std::process::exit(2);
    }
    if !flag(args, "--free") {
        usage("give --free: certificates use the free opening (rules 1), and the command line's default is the tournament rule");
    }
    if arg(args, "--attacker", 1u8) != 1 {
        usage("only Player 1 attacks (claim 1: Player 1 wins)");
    }
    let parse_root = |root_s: &str| -> Vec<usize> {
        let mut root = Vec::new();
        for t in root_s.split(|c: char| c == ' ' || c == ',').filter(|t| !t.is_empty()) {
            if t.eq_ignore_ascii_case("pass") {
                usage("a root pass is not a move: certificates prove positions of real games");
            }
            root.push(parse_cell(t).unwrap_or_else(|| usage(&format!("bad cell {t}"))));
        }
        root
    };
    // --batch FILE: lines "ROOT OUT"; the proofs files are loaded once and one certificate is written per line
    let batch: String = arg(args, "--batch", String::new());
    let jobs: Vec<(Vec<usize>, String)> = if batch.is_empty() {
        let root_s: String = arg(args, "--root", String::new());
        if root_s.is_empty() {
            usage("give --root");
        }
        let out_path: String = arg(args, "--out", String::new());
        if out_path.is_empty() {
            usage("give --out CERT (or - for stdout)");
        }
        vec![(parse_root(&root_s), out_path)]
    } else {
        let text = std::fs::read_to_string(&batch).unwrap_or_else(|e| usage(&format!("--batch {batch}: {e}")));
        text.lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| {
                let mut it = l.split_whitespace();
                let r = it.next().unwrap_or("");
                let out = it.next().unwrap_or_else(|| usage(&format!("--batch: no output path in {l:?}")));
                (parse_root(r), out.to_string())
            })
            .collect()
    };
    let mut proofs: String = arg(args, "--proofs", String::new());
    if let Some(list) = proofs.strip_prefix('@') {
        proofs = std::fs::read_to_string(list).unwrap_or_else(|e| usage(&format!("--proofs @{list}: {e}"))).lines().collect::<Vec<_>>().join(",");
    }
    let files: Vec<String> = proofs.split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
    let allow = flag(args, "--allow-nonstrict-inputs");
    let (hints, notes) = match load_hints(&files, allow, flag(args, "--load-proofs-uncertified"), flag(args, "--seed-all")) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("certify: {e}");
            std::process::exit(2);
        }
    };
    for n in &notes {
        eprintln!("certify: hints from {} ({} bytes, format {}): {}", n.path, n.bytes, n.format, n.note);
    }
    let max_depth: usize = arg(args, "--max-depth", 200usize);
    let depth_cap = certcheck::check::MAX_DEPTH as usize - 1;
    if max_depth > depth_cap {
        usage(&format!("--max-depth {max_depth}: at most {depth_cap} (the checker refuses items nested deeper than {}, and an immediate win after an explicit reply sits one level below the limit)", certcheck::check::MAX_DEPTH));
    }
    let o = EmitOpts {
        vcf_nodes: arg(args, "--vcf-nodes", 100_000u64),
        vcf_depth: arg(args, "--vcf-depth", 20i32),
        vcf_first: !flag(args, "--hint-first"),
        repair_nodes: arg(args, "--repair-nodes", 100_000u64),
        repair_total: arg(args, "--repair-total", 20_000_000u64),
        near: !flag(args, "--no-near"),
        threads: arg(args, "--threads", 1usize),
        seed_in_place: if flag(args, "--seed-all") { 2 } else { flag(args, "--seed-moves") as u8 },
        fail_memo: !flag(args, "--no-fail-memo"),
        repair_seed: if flag(args, "--repair-seed") { files.clone() } else { Vec::new() },
        repair_bytes: (arg(args, "--repair-gb", 0.25f64) * (1u64 << 30) as f64) as usize,
        max_depth,
        max_bytes: size_arg(args, "--max-bytes", 4 << 30),
        seconds: arg(args, "--seconds", 0.0f64),
        anchor_min: arg(args, "--anchor-min", 1024usize),
        anchor_plays: arg(args, "--anchor-plays", 20_000u64),
        share: !flag(args, "--no-share"),
        sym: !flag(args, "--no-sym"),
        memo_bytes: (arg(args, "--memo-mb", 64.0f64) * (1u64 << 20) as f64) as usize,
        templates: !flag(args, "--no-templates"),
        template_max: arg(args, "--template-max", 4096usize),
        p1_tries: arg(args, "--p1-tries", 1usize),
        shadows: !flag(args, "--no-shadow"),
        vcf_bits: arg(args, "--vcf-bits", 20u32),
        fail_fast: !flag(args, "--no-fail-fast"),
        forced: !flag(args, "--no-forced"),
        blind: Vec::new(),
        passes: flag(args, "--passes"),
        assume: {
            // --assume FILE: one move list per line, each proved by another certificate
            let f: String = arg(args, "--assume", String::new());
            let text = if f.is_empty() { String::new() } else { std::fs::read_to_string(&f).unwrap_or_else(|e| usage(&format!("--assume {f}: {e}"))) };
            text.lines()
                .filter(|l| !l.trim().is_empty())
                .map(|l| l.split(',').map(|t| parse_cell(t).unwrap_or_else(|| usage(&format!("--assume: bad move {t}")))).collect())
                .collect()
        },
        progress: true,
    };
    let hash = flag(args, "--hash-inputs");
    let files_json: Vec<String> = notes
        .iter()
        .map(|n| {
            let sha = if hash { pente_core::sha256::file(&n.path).map(|d| pente_core::sha256::hex(&d)).unwrap_or_default() } else { String::new() };
            format!(
                "{{\"path\":{},\"bytes\":{},\"format\":{},\"tag\":{},\"flags\":{},\"admitted\":{},\"admit_bits\":{},\"allowed\":{},\"whitelisted\":{},\"sha256\":{}}}",
                json_str(&n.path),
                n.bytes,
                n.format,
                n.tag.map_or("null".to_string(), |t| t.to_string()),
                n.flags,
                json_str(&n.note),
                n.admit_bits,
                n.allowed,
                n.whitelisted,
                json_str(&sha)
            )
        })
        .collect();
    let features: Vec<&str> = [
        ("bitboard", cfg!(feature = "bitboard")),
        ("bb-opt", cfg!(feature = "bb-opt")),
        ("capfacts", cfg!(feature = "capfacts")),
        ("fusedkey", cfg!(feature = "fusedkey")),
        ("keys64", cfg!(feature = "keys64")),
        ("mimalloc", cfg!(feature = "mimalloc")),
        ("noline", cfg!(feature = "noline")),
        ("seendedup", cfg!(feature = "seendedup")),
        ("snapundo", cfg!(feature = "snapundo")),
        ("tt16", cfg!(feature = "tt16")),
        ("vleaf", cfg!(feature = "vleaf")),
        ("zcount", cfg!(feature = "zcount")),
    ]
    .iter()
    .filter(|x| x.1)
    .map(|x| x.0)
    .collect();
    // the executable's own digest, for reproducibility (the sources are not necessarily committed)
    let exe_sha = std::env::current_exe().ok().and_then(|p| pente_core::sha256::file(&p.to_string_lossy()).ok()).map(|d| pente_core::sha256::hex(&d)).unwrap_or_default();
    let single = batch.is_empty();
    let mut bad = 0;
    for (root, out_path) in &jobs {
        let meta = format!(
            "{{\"emitter\":\"pente certify\",\"engine\":{},\"exe_sha256\":{},\"features\":{},\"date\":{},\"root\":{},\"files\":[{}],\"hints_nonstrict\":{},\"options\":{}}}",
            json_str(env!("CARGO_PKG_VERSION")),
            json_str(&exe_sha),
            json_str(&features.join(",")),
            json_str(&crate::cmds2::today()),
            json_str(&root.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")),
            files_json.join(","),
            notes.iter().any(|n| n.nonstrict()),
            json_str(&format!("{o:?}"))
        );
        let code = one(args, root, out_path, &hints, &o, &meta);
        if single {
            std::process::exit(code);
        }
        println!("certify: batch {} -> {out_path}: exit {code}", root.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(","));
        bad += (code != 0 && code != 3) as usize;
    }
    println!("certify: batch of {} done, {bad} not written whole", jobs.len());
    std::process::exit(if bad == 0 { 0 } else { 1 });
}

/// One certificate for `root` into `out_path` (the hints already loaded); returns the exit code of a single run.
fn one(args: &[String], root: &[usize], out_path: &str, hints: &[pente_core::unfold::Hints], o: &EmitOpts, meta: &str) -> i32 {
    let to_stdout = out_path == "-";
    let tmp = format!("{out_path}.tmp");
    let res = std::thread::scope(|sc| {
        std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn_scoped(sc, || {
            if to_stdout {
                let so = std::io::stdout();
                let mut lock = std::io::BufWriter::with_capacity(1 << 20, so);
                let r = certify(root, hints, o, &mut lock, meta);
                let _ = lock.flush();
                r
            } else {
                let f = std::fs::File::create(&tmp).map_err(|e| format!("{tmp}: {e}"))?;
                let mut bw = std::io::BufWriter::with_capacity(1 << 20, f);
                let r = certify(root, hints, o, &mut bw, meta)?;
                bw.flush().map_err(|e| e.to_string())?;
                drop(bw);
                Ok(r)
            }
        })
        .expect("thread")
        .join()
    });
    let mut rep = match res {
        Ok(Ok(r)) => r,
        Ok(Err(e)) => {
            eprintln!("certify: {e}");
            return 2;
        }
        Err(_) => {
            eprintln!("certify: the emitter panicked");
            return 2;
        }
    };
    if !to_stdout {
        // compaction (untrusted; the checks below read the compacted file): drop the segments no REF chain from the
        // root reaches (those of discarded candidates) and renumber the REFs. Any failure keeps the file as written.
        if !flag(args, "--no-compact") && rep.segments > 1 {
            match compact_in_place(&tmp) {
                Ok(Some(c)) => {
                    eprintln!("certify: compacted: {} unreachable segments dropped, {} -> {} bytes", c.dropped(), c.bytes_in, c.bytes_out);
                    rep.segments -= c.dropped();
                    rep.bytes = c.bytes_out;
                    rep.stats.compact_dropped = c.dropped();
                    rep.stats.compact_saved = c.bytes_in - c.bytes_out;
                }
                Ok(None) => {}
                Err(e) => eprintln!("certify: compaction skipped ({e}); the file is kept as written"),
            }
        }
        if let Err(e) = std::fs::rename(&tmp, &out_path) {
            eprintln!("certify: cannot rename {tmp} to {out_path}: {e}");
            return 2;
        }
    }
    let holes_path: String = arg(args, "--holes", format!("{out_path}.holes"));
    let stats_path: String = arg(args, "--stats", format!("{out_path}.json"));
    if !to_stdout || flag(args, "--holes") {
        let mut s = String::new();
        for h in &rep.holes {
            s += &hole_line(root, h);
            s.push('\n');
        }
        if let Err(e) = std::fs::write(&holes_path, s) {
            eprintln!("certify: {holes_path}: {e}");
        }
    }
    if !to_stdout || flag(args, "--stats") {
        if let Err(e) = std::fs::write(&stats_path, stats_json(&rep) + "\n") {
            eprintln!("certify: {stats_path}: {e}");
        }
    }
    let s = &rep.stats;
    eprintln!(
        "certify: {} bytes, {} segments, {} holes; written moves by source {}; walk effort: {} positions ({} Player 1, {} Player 2: {} P2D, {} P2T), {} DEF, {} explicit replies; moves returned: {} wins, {} VCF, {} file hints, {} shadow, {} repair, {} forced; {} refuted; repairs {} ({} MID, {} proven, {} recovered, {} re-walks ({} hole-free), {} refused by the total); fail-fast {} cuts, {} re-walks; shares {} ({} with a symmetry, {} memo promotions); {:.2} s",
        rep.bytes,
        rep.segments,
        rep.holes.len(),
        pente_core::certify::SRC_NAMES.iter().zip(s.file_src.iter()).map(|(n, v)| format!("{n} {v}")).collect::<Vec<_>>().join(", "),
        s.positions,
        s.p1_nodes,
        s.p2_nodes,
        s.p2d_nodes,
        s.p2t_nodes,
        s.defs,
        s.explicit_replies,
        s.src_win,
        s.src_vcf,
        s.src_file,
        s.src_shadow,
        s.src_repair,
        s.src_forced,
        s.refuted,
        s.repair_calls,
        s.repair_mid,
        s.repair_proven,
        s.repair_recovered,
        s.repair_rewalks,
        s.repair_rewalk_ok,
        s.repair_budget,
        s.ff_cuts,
        s.ff_rewalks,
        s.share_hits,
        s.share_hits_sym,
        s.memo_promotions,
        s.seconds
    );
    for h in rep.holes.iter().take(10) {
        eprintln!("certify: hole {}", hole_line(root, h));
    }
    if !rep.holes.is_empty() {
        println!("certify: {} holes (listed in {holes_path})", rep.holes.len());
        return 1;
    }
    if to_stdout || flag(args, "--no-check") {
        println!("certify: written, no holes, NOT CHECKED (run certcheck check)");
        return 3;
    }
    // advisory: re-read the final file from disk with the checker linked into this build
    let f = match std::fs::File::open(&out_path) {
        Ok(f) => std::io::BufReader::with_capacity(1 << 20, f),
        Err(e) => {
            eprintln!("certify: cannot re-read {out_path}: {e}");
            return 2;
        }
    };
    let t0 = std::time::Instant::now();
    let r = std::thread::Builder::new().stack_size(64 << 20).spawn(move || certcheck::check::check_file(f)).expect("thread").join();
    let want: Vec<u16> = root.iter().map(|&c| pente_core::certify::to_chk(c)).collect();
    match r {
        Ok(Ok(a)) if !a.assumptions.is_empty() => {
            println!("certify: advisory check: ACCEPTED ONLY GIVEN {} ASSUMPTIONS (not a proof by itself; certcheck check exits 3)", a.assumptions.len());
            return 1;
        }
        Ok(Ok(a)) if a.root_moves != want => {
            println!("certify: advisory check: accepted for another root ({:?}, asked {:?})", a.root_moves, want);
            return 1;
        }
        Ok(Ok(a)) => {
            println!("certify: advisory check (in-process; the official verdict is certcheck check): ACCEPTED, {} segments, {} bytes, {:.3} s", a.segments, a.bytes, t0.elapsed().as_secs_f64());
        }
        Ok(Err(e)) => {
            println!("certify: advisory check: REJECTED {:?} at record {:?} offset {}", e.why, e.record, e.offset);
            return 1;
        }
        Err(_) => {
            println!("certify: advisory check panicked");
            return 2;
        }
    }
    0
}
