//! `certcheck`: check, census, dump and corrupt Pente proof certificates (docs/lab/cert-format.md).
//!
//! TRUSTED: the `check` command path (`run_check`, `cmd_check`, `moves_text` / `cells_text` and `main`'s exit
//! codes): open the file or stdin, run `check::check_file` in a thread with a 64 MB stack, and map Ok / Err / a
//! panic or failed join to the exit code 0 (ACCEPTED), 3 (ACCEPTED given assumptions), 1 (REJECTED), 2 (usage, I/O
//! error, panic). The ACCEPTED line states what was proved: the root by name (`rules::cell_name`, trusted output)
//! and by raw checker cell numbers (what the Lean statement `playRoot rootMoves` reads). Nothing else here can print
//! ACCEPTED. A `mutants` build refuses to run.
#![forbid(unsafe_code)]
use certcheck::census::CheckTime;
use certcheck::check::{RULES_PASS, Accepted, Reject, check_file};
use certcheck::rules::cell_name;
use certcheck::sha256::{HashingReader, Sha256, hex};
use std::io::Read;

fn usage() -> ! {
    eprintln!(
        "usage:\n  certcheck check CERT|-\n  certcheck stats CERT... [--lean-factor 10,50] [--json OUT]\n  certcheck dump CERT [--lines N] [--at RECORD:OFFSET]\n  certcheck compact CERT OUT\n  certcheck corrupt CERT --kind K --out BAD [--at BYTE]   (K: {})",
        certcheck::corrupt::KINDS.join(", ")
    );
    std::process::exit(2);
}

fn opt<'a>(args: &'a [String], k: &str) -> Option<&'a str> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).map(String::as_str)
}

fn open(path: &str) -> std::io::Result<Box<dyn Read + Send>> {
    if path == "-" {
        Ok(Box::new(std::io::BufReader::with_capacity(1 << 20, std::io::stdin())))
    } else {
        Ok(Box::new(std::io::BufReader::with_capacity(1 << 20, std::fs::File::open(path)?)))
    }
}

/// The check, in a thread with a 64 MB stack: Ok(result, sha256, seconds) or Err(message) for an I/O error or a
/// panic (both exit 2, never 0).
fn run_check(path: &str) -> Result<(Result<Accepted, Reject>, [u8; 32], f64), String> {
    let path = path.to_string();
    let h = std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || -> Result<(Result<Accepted, Reject>, [u8; 32], f64), String> {
            let r = open(&path).map_err(|e| format!("{path}: {e}"))?;
            let mut hr = HashingReader { inner: r, hash: Sha256::new() };
            let t0 = std::time::Instant::now();
            let res = check_file(&mut hr);
            let secs = t0.elapsed().as_secs_f64();
            // the digest covers the bytes the checker read (all of them when it accepted)
            Ok((res, hr.hash.finish(), secs))
        })
        .map_err(|e| format!("cannot start the checker thread: {e}"))?;
    match h.join() {
        Ok(r) => r,
        Err(_) => Err("the checker panicked".to_string()),
    }
}

/// TRUSTED (part of the verdict line): the root moves by name.
fn moves_text(m: &[u16]) -> String {
    m.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

/// TRUSTED (part of the verdict line): the root moves as raw checker cells (19 * row-from-top + column).
fn cells_text(m: &[u16]) -> String {
    m.iter().map(|c| c.to_string()).collect::<Vec<_>>().join(",")
}

/// TRUSTED (part of the verdict line): which rules the proof is for (nothing for rules 1).
fn rules_text(rules: u16) -> &'static str {
    if rules == RULES_PASS { "under rules 2 (Player 2 may pass) " } else { "" }
}

/// The SHA-256 of this executable (for the record; not part of any decision), or "unknown".
fn exe_sha256() -> String {
    match std::env::current_exe().and_then(std::fs::read) {
        Ok(b) => {
            let mut h = Sha256::new();
            h.update(&b);
            hex(&h.finish())
        }
        Err(_) => "unknown".to_string(),
    }
}

fn cmd_check(args: &[String]) -> i32 {
    let Some(path) = args.get(2) else { usage() };
    match run_check(path) {
        Err(e) => {
            println!("ERROR: {e}");
            2
        }
        Ok((Ok(a), sha, secs)) => {
            let what = format!("({} segments, {} bytes, sha256 {}, {:.3} s wall; {}, exe sha256 {})", a.segments, a.bytes, hex(&sha), secs, certcheck::build_fingerprint(), exe_sha256());
            if a.assumptions.is_empty() {
                let what = format!("{}{what}", rules_text(a.rules));
                println!("ACCEPTED: P1Wins after \"{}\" = cells [{}] {what}", moves_text(&a.root_moves), cells_text(&a.root_moves));
                0
            } else {
                println!(
                    "ACCEPTED GIVEN {} ASSUMPTIONS: P1Wins after \"{}\" = cells [{}] if P1Wins holds at each assumed position {}{what}",
                    a.assumptions.len(),
                    moves_text(&a.root_moves),
                    cells_text(&a.root_moves),
                    rules_text(a.rules)
                );
                for (i, p) in a.assumptions.iter().enumerate() {
                    let cells = |v: u8| (0..361u16).filter(|&c| p.cells[c as usize] == v).map(cell_name).collect::<Vec<_>>().join(" ");
                    println!("  assumption {i}: to move {}, caps {}/{}, P1 [{}], P2 [{}]", p.to_move, p.cap1, p.cap2, cells(1), cells(2));
                }
                3
            }
        }
        Ok((Err(r), _, secs)) => {
            let at = match r.record {
                None => "in the header".to_string(),
                Some(k) => format!("at record {k} (file offset {}) body offset {}", r.file_offset, r.offset),
            };
            println!("REJECTED: {:?} {at} ({:.3} s wall; {}, exe sha256 {})", r.why, secs, certcheck::build_fingerprint(), exe_sha256());
            1
        }
    }
}

fn cmd_stats(args: &[String]) -> i32 {
    let files: Vec<&String> = args[2..].iter().take_while(|a| !a.starts_with("--")).collect();
    if files.is_empty() {
        usage();
    }
    let factors: Vec<f64> = opt(args, "--lean-factor").unwrap_or("10,50").split(',').filter_map(|x| x.trim().parse().ok()).collect();
    let mut json = Vec::new();
    let mut worst = 0;
    let nfiles = files.len();
    // totals: files, bytes, segments, positions checked, plays, holes, checker seconds
    let mut tot = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0.0f64);
    for f in files {
        let c = match open(f).map_err(|e| e.to_string()).and_then(|r| {
            std::thread::Builder::new().stack_size(64 << 20).spawn(move || certcheck::census::census_file(r)).map_err(|e| e.to_string())?.join().map_err(|_| "the census panicked".to_string())?
        }) {
            Ok(c) => c,
            Err(e) => {
                println!("{f}: {e}");
                worst = 2;
                continue;
            }
        };
        // the trusted checker's own wall-clock time; for a rejected file also the share of the bytes it had read when
        // it stopped (the record's start plus the body offset), so the projection extrapolates from the checker, never
        // from the census walk
        let (verdict, ct) = match run_check(f) {
            Ok((Ok(a), _, s)) => (
                if a.assumptions.is_empty() { "ACCEPTED".to_string() } else { format!("ACCEPTED GIVEN {} ASSUMPTIONS", a.assumptions.len()) },
                Some(CheckTime { seconds: s, fraction: 1.0 }),
            ),
            Ok((Err(r), _, s)) => {
                worst = worst.max(1);
                let read = (r.file_offset + r.offset) as f64;
                let fraction = (read / c.bytes.max(1) as f64).clamp(1e-6, 1.0);
                let v = if r.why == certcheck::check::Why::Hole { format!("REJECTED ({} holes; the first at record {:?})", c.holes, r.record) } else { format!("REJECTED ({:?})", r.why) };
                (v, Some(CheckTime { seconds: s, fraction }))
            }
            Err(e) => {
                worst = 2;
                (format!("ERROR ({e})"), None)
            }
        };
        print!("{}", c.report(f, ct, &factors));
        println!("  verdict: {verdict}");
        json.push(c.json(f, &verdict, ct));
        let whole = ct.map_or(0.0, |x| x.seconds / x.fraction.max(1e-9));
        tot = (tot.0 + 1, tot.1 + c.bytes, tot.2 + c.segments, tot.3 + c.checked, tot.4 + c.plays, tot.5 + c.holes, tot.6 + whole);
    }
    if nfiles > 1 {
        println!(
            "TOTAL {} files: {} bytes, {} segments, {} positions checked, {} plays, {} holes, trusted check {:.3} s wall-clock (rejected files extrapolated by bytes){}",
            tot.0,
            tot.1,
            tot.2,
            tot.3,
            tot.4,
            tot.5,
            tot.6,
            factors.iter().map(|f| format!("; Lean at {f}x {:.1} s", tot.6 * f)).collect::<String>()
        );
    }
    if let Some(out) = opt(args, "--json") {
        if let Err(e) = std::fs::write(out, format!("[{}]\n", json.join(",\n"))) {
            eprintln!("{out}: {e}");
            return 2;
        }
    }
    worst
}

fn cmd_dump(args: &[String]) -> i32 {
    let Some(path) = args.get(2) else { usage() };
    let lines: usize = opt(args, "--lines").and_then(|x| x.parse().ok()).unwrap_or(400);
    let b = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            println!("{path}: {e}");
            return 2;
        }
    };
    match certcheck::ast::parse(&b) {
        Ok(c) => {
            if let Some(at) = opt(args, "--at") {
                // the path to an item: RECORD:OFFSET as a REJECTED line names them ("at record R ... body offset O")
                let Some((r, o)) = at.split_once(':').and_then(|(r, o)| Some((r.parse::<usize>().ok()?, o.parse::<usize>().ok()?))) else {
                    usage()
                };
                return match certcheck::ast::locate(&c, r, o) {
                    Ok(t) => {
                        print!("{t}");
                        0
                    }
                    Err(e) => {
                        println!("{e}");
                        1
                    }
                };
            }
            print!("{}", certcheck::ast::dump(&c, lines));
            0
        }
        Err(e) => {
            println!("cannot parse {path}: {e}");
            1
        }
    }
}

fn cmd_corrupt(args: &[String]) -> i32 {
    let (Some(path), Some(kind), Some(out)) = (args.get(2), opt(args, "--kind"), opt(args, "--out")) else { usage() };
    let at = opt(args, "--at").and_then(|x| x.parse().ok());
    let b = match std::fs::read(path) {
        Ok(b) => b,
        Err(e) => {
            println!("{path}: {e}");
            return 2;
        }
    };
    match certcheck::corrupt::corrupt(&b, kind, at) {
        Ok(bad) => match std::fs::write(out, &bad) {
            Ok(()) => {
                println!("wrote {out} ({kind}, {} bytes)", bad.len());
                0
            }
            Err(e) => {
                println!("{out}: {e}");
                2
            }
        },
        Err(e) => {
            println!("cannot apply {kind}: {e}");
            2
        }
    }
}

/// Untrusted: `compact IN OUT` (drop anchors no REF chain from the root reaches; the output is checked like any
/// certificate).
fn cmd_compact(args: &[String]) -> i32 {
    let (Some(input), Some(output)) = (args.get(2), args.get(3)) else { usage() };
    match certcheck::compact::compact_file(input, output) {
        Ok(r) => {
            println!("compacted {input} -> {output}: anchors {} -> {} ({} dropped), bytes {} -> {} (not checked: run certcheck check)", r.anchors_in, r.anchors_out, r.dropped(), r.bytes_in, r.bytes_out);
            0
        }
        Err(e) => {
            println!("cannot compact {input}: {e}");
            1
        }
    }
}

fn main() {
    if cfg!(feature = "mutants") {
        eprintln!("certcheck: this is a mutant build (feature mutants), not a checker");
        std::process::exit(2);
    }
    let args: Vec<String> = std::env::args().collect();
    let code = match args.get(1).map(String::as_str) {
        Some("check") => cmd_check(&args),
        Some("stats") => cmd_stats(&args),
        Some("dump") => cmd_dump(&args),
        Some("corrupt") => cmd_corrupt(&args),
        Some("compact") => cmd_compact(&args),
        _ => usage(),
    };
    std::process::exit(code);
}
