//! `vcf-bench`: the continuous-four solver alone, on the calls df-pn makes, for speed comparisons of builds.
//!
//! From each position of data/bench2.txt (free rule) a few deterministic random walks; at every position of a walk
//! the calls a df-pn node makes: the side to move's continuous fours (`solve`), the other side's with its zone
//! (`solve_zone`, a quiet defender node), and the hidden-threat test after each of 8 nearby candidate moves. The
//! solvers keep their failure tables across calls, as df-pn's do. Prints the node count and a checksum of the
//! results (equal for two builds that search alike) and the thread's CPU time.
use crate::arg;
use pente_core::board::*;
use pente_core::play::Rng;
use pente_core::threat::{Vcf, flip_side};
use std::time::Instant;

/// CPU seconds of the calling thread (wall-clock seconds where not available).
pub fn thread_cpu_s(t0: Instant) -> f64 {
    #[cfg(windows)]
    {
        #[repr(C)]
        #[derive(Default)]
        struct Ft {
            lo: u32,
            hi: u32,
        }
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetCurrentThread() -> isize;
            fn GetThreadTimes(h: isize, c: *mut Ft, e: *mut Ft, k: *mut Ft, u: *mut Ft) -> i32;
        }
        let (mut c, mut e, mut k, mut u) = (Ft::default(), Ft::default(), Ft::default(), Ft::default());
        // SAFETY: plain out-parameters
        let ok = unsafe { GetThreadTimes(GetCurrentThread(), &mut c, &mut e, &mut k, &mut u) };
        if ok != 0 {
            let f = |x: &Ft| ((x.hi as u64) << 32 | x.lo as u64) as f64 * 1e-7;
            return f(&k) + f(&u);
        }
    }
    t0.elapsed().as_secs_f64()
}

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    match cmd {
        "vcf-bench" => vcf_bench(args),
        "proofs-diff" => proofs_diff(args),
        "proofs-mode" => proofs_mode(args),
        // proof certificates (docs/lab/cert-format.md): src/cmds10.rs
        #[cfg(feature = "certify")]
        "certify" => crate::cmds10::run(args),
        #[cfg(not(feature = "certify"))]
        "certify" => {
            eprintln!("this build has no certify feature");
            std::process::exit(2);
        }
        _ => crate::cmds2::run(cmd, args, threads, tournament),
    }
}

/// `proofs-diff --in FILE --base A,B,... --out FILE`: the records of a proofs file that its seed files do not hold
/// (`pente_core::dfpn::proofs_diff`; the files may come from tables of different sizes).
fn proofs_diff(args: &[String]) {
    let input: String = arg(args, "--in", String::new());
    let out: String = arg(args, "--out", String::new());
    let bases: String = arg(args, "--base", String::new());
    let bases: Vec<String> = bases.split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect();
    if input.is_empty() || out.is_empty() || bases.is_empty() || input == out {
        eprintln!("usage: pente proofs-diff --in FILE --base A,B,... --out FILE (out differs from in)");
        std::process::exit(2);
    }
    let t0 = Instant::now();
    match pente_core::dfpn::proofs_diff(&input, &bases, &out) {
        // one line (pdiff.py keeps it whole in its manifest); a tagged diff's mode at its end
        Ok(d) => println!(
            "proofs-diff: {} records in (table 2^{} buckets, merged in the order of 2^{}), {} kept, {} dropped (in the bases); {:.1} s{}",
            d.input,
            d.input_bits,
            d.merge_bits,
            d.kept,
            d.dropped,
            t0.elapsed().as_secs_f64(),
            if d.mode != 0 { format!("; mode {}", pente_core::hygiene::mode_line(d.mode)) } else { String::new() }
        ),
        Err(e) => {
            eprintln!("proofs-diff: {e}");
            std::process::exit(1);
        }
    }
}

/// The repo root: the directory whose native/strict-whitelist.txt the gate finds (`default_whitelist_path`).
fn repo_root() -> Option<std::path::PathBuf> {
    let wl = pente_core::hygiene::default_whitelist_path()?;
    let p = std::fs::canonicalize(wl).ok()?;
    p.parent()?.parent().map(|x| x.to_path_buf())
}

/// `path` relative to the repo root with forward slashes when it lies inside it (pasteable into the whitelist),
/// else as given.
fn repo_relative(path: &str, root: Option<&std::path::Path>) -> String {
    let (Some(root), Ok(abs)) = (root, std::fs::canonicalize(path)) else {
        return path.replace('\\', "/");
    };
    match abs.strip_prefix(root) {
        Ok(r) => r.to_string_lossy().replace('\\', "/"),
        Err(_) => path.replace('\\', "/"),
    }
}

/// What a file is, for `proofs-mode`: (kind, mode tag (None: untagged), extra text).
fn file_kind(path: &str) -> std::io::Result<(String, Option<u16>, String)> {
    use std::io::{BufRead, Read};
    let mut f = std::fs::File::open(path)?;
    let len = f.metadata()?.len();
    let mut head = [0u8; 16];
    let k = f.read(&mut head)?;
    if k == 16 && &head[..8] == b"PNPROOF\x03" && len >= 32 && (len - 32) % 15 == 0 {
        let tag = u16::from_le_bytes([head[14], head[15]]);
        let flags = head[12];
        let mut x = format!("{} records, {}", (len - 32) / 15, if flags & 1 != 0 { "complete" } else { "partial" });
        if flags & pente_core::dfpn::PROOFS_UNCERTIFIED != 0 {
            x += &format!(", UNCERTIFIED ({})", pente_core::dfpn::uncertified_names(flags & pente_core::dfpn::PROOFS_UNCERTIFIED));
        }
        if !pente_core::hygiene::tag_known(tag) {
            x += &format!(", a mode tag this build does not know (0x{tag:04x})");
        }
        return Ok(("proofs file (format 3)".into(), (tag != 0).then_some(tag), x));
    }
    if k >= 8 && &head[..8] == b"PNPROOF\x02" {
        return Ok(("proofs file (format 2)".into(), None, String::new()));
    }
    if k >= 11 && head.starts_with(b"pente-ptree") {
        let r = std::io::BufReader::new(std::fs::File::open(path)?);
        let mut mode = None;
        let mut unc = String::new();
        for l in r.lines() {
            let l = l?;
            if l.starts_with("node ") {
                break;
            }
            if let Some(rest) = l.strip_prefix("mode ") {
                mode = pente_core::hygiene::parse_mode_line(rest);
            }
            if let Some(rest) = l.strip_prefix("uncertified ") {
                unc = format!("UNCERTIFIED ({rest})");
            }
        }
        return Ok(("tree file".into(), mode, unc));
    }
    Ok(("other (format 1 or not a proofs file)".into(), None, String::new()))
}

/// Resolves a seed path from a command line: as given, then under the repo root, its native/, and `dir`.
fn resolve_seed(s: &str, root: Option<&std::path::Path>, dir: &std::path::Path) -> Option<String> {
    let s = s.trim_matches('"');
    let mut cands = vec![std::path::PathBuf::from(s)];
    if let Some(r) = root {
        cands.push(r.join(s));
        cands.push(r.join("native").join(s));
    }
    cands.push(dir.join(s));
    cands.into_iter().find(|p| p.is_file()).map(|p| p.to_string_lossy().into_owned())
}

/// `proofs-mode FILE... [--strict-whitelist WL]`: each file's SHA-256 (as sha256sum prints it), kind, mode tag and
/// status on the reviewed strict whitelist (native/strict-whitelist.txt; an ad hoc `--strict-whitelist` list's
/// status too, which establishes nothing here). For an untagged file not on the reviewed list, also what its run
/// files say (`hygiene::scan_provenance`: args.txt, flags.txt, config.txt, the `command:` lines of its directory's
/// logs), and a ready whitelist line only when: a log there holds a command line that wrote this very file (by
/// path) and started it fresh (no --resume, no --load-proofs), and no log's first such line resumed it; no
/// infinite-board option (or fx-explore's `--explore-*`) and no uncertified mode (`--gomoku`, `--threat`,
/// `--zone-transfer`) appears in any of them; and every seed is untagged and on the reviewed list (a seed tagged
/// now was rewritten after the run: builds before mode tags refuse tagged files). Else why not. It is an aid: the
/// reviewer still reads the run files. Exit 1 when a file cannot be read.
fn proofs_mode(args: &[String]) {
    use pente_core::hygiene::*;
    use pente_core::sha256;
    let mut files: Vec<&String> = Vec::new();
    let mut i = 2;
    while i < args.len() {
        if args[i] == "--strict-whitelist" {
            i += 2;
            continue;
        }
        files.push(&args[i]);
        i += 1;
    }
    if files.is_empty() {
        eprintln!("usage: pente proofs-mode FILE... [--strict-whitelist WL]");
        std::process::exit(2);
    }
    let root = repo_root();
    // the list the gate reads (the reviewed one, or --strict-whitelist's) and the reviewed list itself: only the
    // reviewed list establishes a seed or a paste line (an ad hoc list's admissions taint runs, adhoc-whitelist)
    let given = gate().map(|g| g.whitelist());
    let reviewed: Result<Whitelist, String> = match given {
        Some(Ok(w)) if !w.adhoc => Ok(w.clone()),
        _ => match default_whitelist_path() {
            Some(p) => Whitelist::load(&p, false),
            None => Err("no reviewed strict whitelist found (native/strict-whitelist.txt under an ancestor of the exe's or the current directory)".to_string()),
        },
    };
    let adhoc: Option<&Whitelist> = match given {
        Some(Ok(w)) if w.adhoc => Some(w),
        _ => None,
    };
    let on_reviewed = |d: &[u8; 32]| reviewed.as_ref().is_ok_and(|w| w.contains(d));
    let mut bad = false;
    for f in files {
        let (kind, tag, extra) = match file_kind(f) {
            Ok(k) => k,
            Err(e) => {
                eprintln!("{f}: {e}");
                bad = true;
                continue;
            }
        };
        let d = match sha256::file(f) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("{f}: {e}");
                bad = true;
                continue;
            }
        };
        let rel = repo_relative(f, root.as_deref());
        let mut wl_text = match &reviewed {
            Ok(w) => format!("{} the strict whitelist {}", if w.contains(&d) { "on" } else { "not on" }, w.path),
            Err(e) => format!("reviewed whitelist unavailable: {e}"),
        };
        if let Some(a) = adhoc {
            wl_text += &format!("; {} the ad hoc list {} (which establishes nothing here)", if a.contains(&d) { "on" } else { "not on" }, a.path);
        }
        println!("sha256 {}  {rel}  {kind}: {}{}; {wl_text}", sha256::hex(&d), mode_text(tag), if extra.is_empty() { String::new() } else { format!(" ({extra})") });
        if tag.is_some() || (!kind.starts_with("proofs file") && kind != "tree file") || on_reviewed(&d) {
            continue;
        }
        // an untagged file not on the reviewed list: what made it?
        let dir = std::path::Path::new(f.as_str()).parent().map(|p| if p.as_os_str().is_empty() { std::path::Path::new(".") } else { p }).unwrap_or(std::path::Path::new("."));
        let p = scan_provenance(std::path::Path::new(f.as_str()), root.as_deref());
        let none = |v: &Vec<String>| if v.is_empty() { "none".to_string() } else { v.join(", ") };
        println!(
            "  provenance: {} command lines or flag files in {}; {} of the logs' command lines wrote this file ({} fresh starts); infinite-board options: {}; uncertified modes: {}; seeds: {}",
            p.commands,
            none(&p.sources),
            p.own,
            p.own_fresh,
            none(&p.ib),
            none(&p.uncertified),
            none(&p.seeds)
        );
        let mut why: Vec<String> = Vec::new();
        if p.commands == 0 {
            why.push("no args.txt, flags.txt, config.txt or log with a command: line next to it".into());
        } else if p.own == 0 {
            why.push("no command: line in a log here names this file as what it wrote (its --tree, its --proofs or its tree's proofs file; a run made elsewhere and copied here has its logs elsewhere): check by hand".into());
        } else if p.own_fresh == 0 {
            why.push("every command line here that wrote it resumed or reloaded it (--resume, --load-proofs): the tree or proofs file it started from is not accounted for here (check by hand)".into());
        }
        for l in &p.resumed_first {
            why.push(format!("the first command line in {l} that wrote it resumes or reloads it: the start it continued is not in that log (check by hand)"));
        }
        if !p.ib.is_empty() {
            why.push(format!("its runs used infinite-board options ({})", p.ib.join(", ")));
        }
        if !p.uncertified.is_empty() {
            why.push(format!("its runs used uncertified modes ({}), which a legacy tree does not record", p.uncertified.join(", ")));
        }
        if let (Err(e), false) = (&reviewed, p.seeds.is_empty()) {
            why.push(format!("its seeds cannot be checked: {e}"));
        }
        for s in &p.seeds {
            let Some(sp) = resolve_seed(s, root.as_deref(), dir) else {
                why.push(format!("seed {s} not found (check it by hand)"));
                continue;
            };
            let srel = repo_relative(&sp, root.as_deref());
            match file_kind(&sp) {
                // an untagged file's run was a build before mode tags, which refuses every tagged file
                Ok((_, Some(t), _)) => why.push(format!(
                    "seed {srel} is tagged now ({}): builds before mode tags refuse tagged files, so it was rewritten after this run and the bytes that run loaded are unknown (check by hand)",
                    mode_line(t)
                )),
                Ok(_) => match sha256::file(&sp) {
                    Ok(sd) if on_reviewed(&sd) => {}
                    Ok(sd) if adhoc.is_some_and(|a| a.contains(&sd)) => why.push(format!("seed {srel} is listed only on the ad hoc list, not on the reviewed strict whitelist")),
                    Ok(_) => why.push(format!("seed {srel} is not on the reviewed strict whitelist")),
                    Err(e) => why.push(format!("seed {srel} cannot be read ({e})")),
                },
                Err(e) => why.push(format!("seed {srel} cannot be read ({e})")),
            }
        }
        if why.is_empty() {
            println!(
                "  whitelist line: {}  {rel}  {} command lines wrote it ({} fresh starts; in {}), no infinite-board option, {}",
                sha256::hex(&d),
                p.own,
                p.own_fresh,
                p.sources.join(" "),
                if p.seeds.is_empty() { "no seeds".to_string() } else { format!("seeds whitelisted: {}", p.seeds.len()) }
            );
        } else {
            println!("  do not whitelist: {}", why.join("; "));
        }
    }
    if bad {
        std::process::exit(1);
    }
}

fn vcf_bench(args: &[String]) {
    let path: String = arg(args, "--file", "../data/bench2.txt".to_string());
    let walks: usize = arg(args, "--walks", 4);
    let plies: usize = arg(args, "--plies", 14);
    let reps: usize = arg(args, "--reps", 1);
    let probe: u64 = arg(args, "--probe", 20_000);
    let hidden: u64 = arg(args, "--hidden", 3000);
    let s = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let starts: Vec<Position> = s
        .lines()
        .filter(|l| !l.trim().is_empty())
        .filter_map(|l| Position::from_moves(&l.split(' ').filter_map(parse_cell).collect::<Vec<_>>(), false).ok())
        .collect();
    let t0 = Instant::now();
    let c0 = thread_cpu_s(t0);
    let (mut nodes, mut calls, mut wins, mut sum) = (0u64, 0u64, 0u64, 0u64);
    for rep in 0..reps {
        // fresh solvers each repetition (the failure tables start empty)
        let mut vcf = Vcf::with_bits(probe, 20);
        let mut hid = Vcf::with_bits(hidden, 18);
        for (i, p0) in starts.iter().enumerate() {
            for w in 0..walks {
                let mut rng = Rng(0x5eed + (i * 1000 + w) as u64);
                let mut p = p0.clone();
                for _ in 0..plies {
                    if p.winner != 0 {
                        break;
                    }
                    vcf.limit = probe;
                    let r = vcf.solve(&mut p, 10);
                    nodes += vcf.nodes;
                    calls += 1;
                    if let Some(l) = r {
                        wins += 1;
                        sum = sum.wrapping_mul(31).wrapping_add(l.len() as u64 * 1000 + l[0] as u64);
                    }
                    flip_side(&mut p);
                    let r = vcf.solve_zone(&mut p, 10);
                    nodes += vcf.nodes;
                    calls += 1;
                    if r.is_some() {
                        wins += 1;
                        let mut z = vcf.zone().clone();
                        z.sort_unstable();
                        for c in z {
                            sum = sum.wrapping_mul(31).wrapping_add(c as u64);
                        }
                    }
                    flip_side(&mut p);
                    // nearby empty cells, in a random order: the first 8 get the hidden-threat test
                    let mut near: Vec<usize> =
                        tables().onboard.iter().map(|&c| c as usize).filter(|&c| p.board[c] == EMPTY && p.near[0][c] > 0).collect();
                    for k in 0..near.len() {
                        let j = k + rng.below(near.len() - k);
                        near.swap(k, j);
                    }
                    for &c in near.iter().take(8) {
                        p.make(c);
                        if p.winner == 0 {
                            flip_side(&mut p);
                            hid.limit = hidden;
                            let h = hid.solve(&mut p, 8).is_some();
                            nodes += hid.nodes;
                            calls += 1;
                            wins += h as u64;
                            sum = sum.wrapping_mul(31).wrapping_add(h as u64);
                            flip_side(&mut p);
                        }
                        p.undo();
                    }
                    if near.is_empty() {
                        break;
                    }
                    // the walk goes on with one of the cells
                    p.make(near[rng.below(near.len().min(12))]);
                }
            }
        }
        if rep == 0 {
            eprintln!("rep 0: {nodes} nodes");
        }
    }
    let cpu = thread_cpu_s(t0) - c0;
    let wall = t0.elapsed().as_secs_f64();
    println!(
        "vcf-bench: {} starts x {walks} walks x {plies} plies x {reps} reps; {calls} calls, {wins} wins, {nodes} nodes, checksum {sum:016x}; {cpu:.2} CPU-s ({wall:.2} s wall); {:.0} nodes per CPU-s, {:.2} us per call",
        starts.len(),
        nodes as f64 / cpu,
        cpu * 1e6 / calls as f64
    );
}
