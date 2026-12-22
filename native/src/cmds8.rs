//! `pente dfpn-tree`: job-level proof-number search over a persistent top tree (src/ptree.rs).
//!
//! Solve (or continue with `--resume`):
//!   pente dfpn-tree [--free] --root "K10 J11 ..." [--attacker 1] [--threads N] [--seconds S] [--tt-gb G]
//!       (a root token `pass`: the side to move passes, as at a pass child; "K10 pass" is E7's root,
//!       Player 1 to move with one stone)
//!       [--tree FILE] [--proofs FILE] [--out FILE] [--log FILE] [--resume] [--no-load-proofs] [--overwrite]
//!       [--save-every S] [--proofs-every S] [--stop-file FILE] [--max-jobs N]
//!       [--seed-proofs "FILE,FILE"] [--proofs-assume-epoch 2]   (other runs' proofs files, loaded first)
//!       [--rereplay-wide N]   (on --resume, before the workers: pass proofs replayed again into AND nodes with
//!       at least N fresh explicit replies, default 50, 0 off)
//!       [--no-table-sweep]   (on --resume, after the seeds load, every open node the table decides is closed, not
//!       only the nodes on lines the search picks; this flag turns that off)
//!     (--proofs and --log default to <tree stem>-proofs.bin and <tree stem>.log; a <tree>.lock file keeps a
//!     second run off the same tree)
//!     the tree: [--job-nodes N] [--and-job-nodes N] [--max-doublings K] [--expand-after K] [--or-start K]
//!       [--or-cands K] [--or-engine] [--widen-factor K] [--replay-budget B] [--sib-replays K] [--sib-budget B]
//!     its selection prices: [--tree-prices old|new] picks the defaults (old: the selection before 30 November,
//!       kept by default; new: `TreeOpts::new_prices`, the prices of 30 November), and each knob can be set:
//!       [--tree-pass-cost C] [--pass-growth G] [--pass-expand-order K] [--pass-jobs J] [--park-pn P]
//!       [--replay-pn P] [--wd-pn P] [--wd-growth G] [--reply-pn P] [--next-own-price true|false]
//!       [--expand-wd-pass true|false] [--short-lists-end true|false]
//!       (old: AND job nodes 0 = --job-nodes; pass cost 150, growth 1, no order limit, park 0 = --wd-pn, replay
//!       0 = --tree-pass-cost; wd 3000, growth 1; reply 1; false, true, false. new: AND job nodes 20000; pass cost
//!       3000, growth 4, expand order 1, 2 jobs, park 100000, replay 100; wd 3000, growth 1; reply 20; true,
//!       false, true)
//!     the jobs (as `pente dfpn`): [--width 10] [--widen 5] [--hidden-cands 8] [--pass-cost 150]
//!       [--sim-budget 4000] [--probe 5000] [--max-depth 60] [--memo-bits N] [--sim-giveup N --sim-ratio R]
//!       [--no-capture-threats] [--capture-opens] [--vct-threats N] [--no-loaded-hints]
//!       [--b14 K] [--b14-nodes N]   (B14, off by default: zone nodes narrowed by up to K more wins after the pass) ...
//!     replays and hints (off by default): [--replay-probe N] (continuous-four node limit inside the tree's
//!       replays; with --replay-budget 100000, the pass-proof replay fix) [--pass-replay-probe N] (the same inside
//!       the jobs' own pass stages) [--replay-soft] (the replays' step proofs never evict other proofs, so a
//!       template survives its own replays) [--stone-hint] (jobs under a reply try the AND node's pass-proof moves first)
//!       [--replay-log] (one line per AND node on its pass-proof replays)
//!     twins (off by default; twin.rs): [--twin-replay] (open leaves and reply-stage replies with a proven mirror or
//!       shift twin in the table get its proof replayed through the cell map; OR candidates get the twin's move
//!       first) [--twin-budget B] (steps and repair MID calls per replay, default 10,000,000) [--twin-max K]
//!       (twins per position, 4) [--twin-orients K] (orientations per twin, 1) [--twin-no-hint] (no four-line hint) [--twin-log]
//!       [--twin-repair N] (where the twin's proof fails at a node, a df-pn search of N MID calls there, and the
//!       node's own pass proof for its replies; default 10,000, 0 off) [--twin-sweep D] (every 32 results,
//!       open nodes at most D plies below the root with a proven twin get a replay; default 1, 0 off)
//!       [--twin-reply-budget B] (steps of a replay in the reply stage, default 100,000; replies it leaves open
//!       become children, replayed with --twin-budget at their evaluation)
//!     (`LOADED` proofs, from partial or format 2 seed files, are replayed as move hints unless --no-loaded-hints)
//!     (certified modes only: `--threat` (VCT zones) is refused, and `--zone-transfer` (proof transfer) is not
//!     offered, since the tree file does not record the mode and their proofs would pass as ordinary ones)
//!     hygiene (src/hygiene.rs): the tree, proofs file and .meta record the run's infinite-board mode (a mode tag,
//!       tainted by every file loaded). A run without infinite-board options refuses a seed, own proofs file or
//!       resumed tree tagged non-strict, or untagged and not on the strict whitelist (native/strict-whitelist.txt,
//!       found from the exe's or the current directory): [--allow-nonstrict-inputs] loads them anyway (this run's
//!       files are then tagged non-strict); [--strict-whitelist FILE] reads another list (an ad hoc one: the files
//!       it admits tag this run's files adhoc-whitelist). A resumed tree recording uncertified modes (an
//!       `uncertified` line, e.g. Gomoku's) needs --load-proofs-uncertified, unless this run's jobs use that mode.
//! Check a proven tree with the zone-free checker (prints VERIFIED and exits 0 only when the whole proof holds;
//! refuses every infinite-board option, `hygiene::refuse_ib_flags`):
//!   pente dfpn-tree --verify --tree FILE [--node "MOVES"] [--threads N] [--check-nodes N] [--check-width W]
//!       [--only-file FILE]   (re-check only the positions listed, e.g. an earlier pass's "not confirmed" lines)
//!       [--check-widen K] [--check-mb M] [--check-capture-threats]   (--node: a proven subtree, moves from the
//!       root; the checker's continuous fours are fours-only unless --check-capture-threats)
//! Check a box run's proof outward (A9, exploration; docs/lab/box-check.md): walk it along its own moves and give
//! every reply the box dropped a df-pn job (with the box still on when --box W --box-p2 is given, else without):
//!   pente dfpn-tree --box-check W --tree FILE --hints PROOFS [--box-check-nodes N] [--box-check-depth D] [--near ...]
//! Print a tree:
//!   pente dfpn-tree --show --tree FILE [--show-depth D] [--show-per K]
use crate::arg;
use pente_core::board::*;
use pente_core::dfpn::{Dfpn, Table};
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use std::io::Write;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

fn flag(args: &[String], k: &str) -> bool {
    args.iter().any(|a| a == k)
}

/// The jobs' df-pn settings: `pente dfpn`'s flags, with the tree's defaults (width 10, widen 5, hidden-threat
/// checks on the first 8 candidates, as `dfpn-opening` uses with widening).
fn job_opts(args: &[String]) -> ProveOpts {
    let d = TreeOpts::default().job;
    let mut o = d.clone();
    o.attacker_width = arg(args, "--width", d.attacker_width);
    // `--threat` is refused in `run` (VCT zones are not certified, and the tree does not record the mode)
    o.threat_mode = false;
    o.max_depth = arg(args, "--max-depth", d.max_depth);
    o.pass_proofs = !flag(args, "--no-pass");
    o.pass_cost = arg(args, "--pass-cost", d.pass_cost);
    o.sim_budget = arg(args, "--sim-budget", d.sim_budget);
    o.probe_nodes = arg(args, "--probe", d.probe_nodes);
    o.engine_plies = arg(args, "--engine-plies", d.engine_plies);
    o.engine_nodes = arg(args, "--engine-nodes", d.engine_nodes);
    o.widen_step = arg(args, "--widen", d.widen_step);
    o.hidden_cands = arg(args, "--hidden-cands", if o.widen_step > 0 { d.hidden_cands } else { 0 });
    o.hidden_nodes = arg(args, "--hidden-nodes", d.hidden_nodes);
    o.def_vcf_div = arg(args, "--def-vcf-div", d.def_vcf_div);
    o.eval_init = arg(args, "--eval-init", d.eval_init);
    o.sim_siblings = arg(args, "--sim-siblings", d.sim_siblings);
    o.own_child = flag(args, "--sim-own-child");
    o.replay_repair = arg(args, "--replay-repair", d.replay_repair);
    o.replay_repair_or = flag(args, "--replay-repair-or");
    o.eps_div = arg(args, "--eps-div", d.eps_div);
    o.no_zone = flag(args, "--no-zone");
    if flag(args, "--no-must-defend") {
        o.must_defend = false;
    } else if flag(args, "--must-defend") {
        o.must_defend = true;
    }
    o.must_defend_nodes = arg(args, "--must-defend-nodes", d.must_defend_nodes);
    o.keep_tactical = arg(args, "--keep-tactical", d.keep_tactical);
    if flag(args, "--no-keep-tactical") {
        o.keep_tactical = 0;
    }
    // capture threats in the threat solvers and at forced nodes (on by default, as in every df-pn command);
    // proof transfer (`--zone-transfer`) is not offered here: its long checks have not run
    if flag(args, "--no-capture-threats") {
        o.capture_threats = false;
    } else if flag(args, "--capture-threats") {
        o.capture_threats = true;
    }
    if flag(args, "--no-capture-opens") {
        o.capture_opens = false;
    } else if flag(args, "--capture-opens") {
        o.capture_opens = true;
    }
    o.vct_threats = arg(args, "--vct-threats", o.vct_threats);
    // wide-node bookkeeping in mid() (ProveOpts::wide_node; docs/lab/widenode.md), off by default
    o.wide_node = arg(args, "--wide-node", d.wide_node);
    // Gomoku mode (gomoku.rs): --gomoku 1 threat-space wins at attacker nodes, 2 their zones at quiet defender
    // nodes, 3 both; +4 local mode (defender captures allowed off the line, attacker-node wins only)
    o.gomoku = arg(args, "--gomoku", o.gomoku);
    o.gomoku_nodes = arg(args, "--gomoku-nodes", o.gomoku_nodes);
    o.gomoku_depth = arg(args, "--gomoku-depth", o.gomoku_depth);
    if o.gomoku != 0 {
        eprintln!("warning: --gomoku {} (Gomoku mode) is an experiment: proofs files this run saves are marked uncertified and load only with --load-proofs-uncertified", o.gomoku);
    }
    // replays take LOADED proofs (seeded from partial or format 2 files) as move hints: on by default
    if flag(args, "--no-loaded-hints") {
        o.loaded_hints = false;
    }
    rzs_flags(&mut o, args);
    o.zone_budget = arg(args, "--zone-budget", d.zone_budget);
    crate::cmds7::tss_opts(&mut o, args);
    // the pass-proof replay fix (docs/state-reduction.md, strategy 2; off by default): node limit of the
    // continuous-four searches inside the tree's replays, and inside the jobs' own pass-stage replays
    o.replay_probe = arg(args, "--replay-probe", d.replay_probe);
    o.pass_replay_probe = arg(args, "--pass-replay-probe", d.pass_replay_probe);
    // the replays' step proofs never evict other proofs, the template's among them (`Table::put_soft`)
    o.replay_soft = flag(args, "--replay-soft");
    // strategy 3(a) (off by default): the AND node's pass proof orders the attacker's moves in its replies' jobs
    o.stone_hint = flag(args, "--stone-hint");
    // mirror and shift twins (twin.rs): replays of proven twins at leaves and in the reply stage
    o.twin_replay = flag(args, "--twin-replay");
    o.twin_hint = !flag(args, "--twin-no-hint");
    o.twin_budget = arg(args, "--twin-budget", d.twin_budget);
    o.twin_max = arg(args, "--twin-max", d.twin_max);
    o.twin_orients = arg(args, "--twin-orients", d.twin_orients);
    o.twin_repair = arg(args, "--twin-repair", d.twin_repair);
    o.twin_sweep = arg(args, "--twin-sweep", d.twin_sweep);
    o.twin_reply_budget = arg(args, "--twin-reply-budget", d.twin_reply_budget);
    // B14 (off by default): up to K more continuous-four wins after the pass at zone nodes, the defender's list
    // narrowed to their zones' intersection (`ProveOpts::b14`); --b14-nodes: each search's budget
    o.b14 = arg(args, "--b14", d.b14);
    o.b14_nodes = arg(args, "--b14-nodes", d.b14_nodes);
    o
}

/// `--rzs`: relevance zones at quiet defender nodes (RZS, an exploration mode: `ProveOpts::rzs`, with proof
/// transfer at the lemma's conditions); the tree records the mode in its engine line and its proofs files are
/// marked uncertified. `--rzs-census`: count what RZS would cover at every pass stage and AND expansion, with no
/// change to the search (no transfers). Shared with `pente dfpn`'s flags (cmds7.rs).
pub fn rzs_flags(o: &mut ProveOpts, args: &[String]) {
    if flag(args, "--rzs-census") || flag(args, "--rzs-survey") {
        o.rzs = 1;
        o.rzs_census = true;
        o.rzs_survey = flag(args, "--rzs-survey");
        o.zone_transfer = 0;
    } else if flag(args, "--rzs") {
        o.rzs = 1;
        o.zone_transfer = 2;
        eprintln!("warning: --rzs is an exploration mode (relevance zones at quiet nodes, with proof transfer; not checked by the long tests): its proofs are uncertified");
    }
}

fn tree_opts(args: &[String]) -> TreeOpts {
    let prices: String = arg(args, "--tree-prices", "old".to_string());
    let d = match prices.as_str() {
        "new" => TreeOpts::new_prices(),
        "old" => TreeOpts::default(),
        x => {
            eprintln!("--tree-prices takes old or new, not {x}");
            std::process::exit(2);
        }
    };
    TreeOpts {
        job: job_opts(args),
        job_nodes: arg(args, "--job-nodes", d.job_nodes),
        and_job_nodes: arg(args, "--and-job-nodes", d.and_job_nodes),
        max_doublings: arg(args, "--max-doublings", d.max_doublings),
        expand_after: arg(args, "--expand-after", d.expand_after),
        or_start: arg(args, "--or-start", d.or_start),
        or_cands: arg(args, "--or-cands", d.or_cands),
        or_engine: flag(args, "--or-engine"),
        widen_factor: arg(args, "--widen-factor", d.widen_factor),
        pass_cost: arg(args, "--tree-pass-cost", d.pass_cost),
        pass_growth: arg(args, "--pass-growth", d.pass_growth),
        pass_expand_order: arg(args, "--pass-expand-order", d.pass_expand_order),
        pass_jobs: arg(args, "--pass-jobs", d.pass_jobs),
        park_pn: arg(args, "--park-pn", d.park_pn),
        replay_pn: arg(args, "--replay-pn", d.replay_pn),
        wd_pn: arg(args, "--wd-pn", d.wd_pn),
        wd_growth: arg(args, "--wd-growth", d.wd_growth),
        reply_pn: arg(args, "--reply-pn", d.reply_pn),
        own_price_next: arg(args, "--next-own-price", d.own_price_next),
        expand_wd_pass: arg(args, "--expand-wd-pass", d.expand_wd_pass),
        short_lists_end: arg(args, "--short-lists-end", d.short_lists_end),
        replay_budget: arg(args, "--replay-budget", d.replay_budget),
        sib_replays: arg(args, "--sib-replays", d.sib_replays),
        sib_budget: arg(args, "--sib-budget", d.sib_budget),
        memo_bits: if flag(args, "--memo-bits") { Some(arg(args, "--memo-bits", 20)) } else { None },
        giveup: if flag(args, "--sim-giveup") || flag(args, "--sim-ratio") { Some((arg(args, "--sim-giveup", 12), arg(args, "--sim-ratio", 3))) } else { None },
    }
}

pub fn run(_cmd: &str, args: &[String], threads: usize, tournament: bool) {
    // certified job modes only: the tree file does not record the mode (`ptree::check_job_modes`)
    for (f, on, why) in [
        ("--threat", flag(args, "--threat"), pente_core::threat::VCT_ZONE_WARNING),
        ("--zone-transfer", arg(args, "--zone-transfer", 0u8) > 0, "proof transfer is an experiment: the transfer lemma's long checks have not run on this build"),
    ] {
        if on {
            eprintln!("dfpn-tree does not take {f}: the tree file does not record the jobs' mode, so its proofs would pass as certified ones ({why})");
            std::process::exit(2);
        }
    }
    if flag(args, "--box-check") {
        box_check(args, tournament);
    } else if flag(args, "--verify") {
        verify(args, threads, tournament);
    } else if flag(args, "--dups") {
        // transposition statistics of a tree (read-only)
        let path: String = arg(args, "--tree", String::new());
        match Tree::load(&path, tree_opts(args)) {
            Ok(t) => {
                for l in t.dup_report() {
                    println!("{l}");
                }
            }
            Err(e) => eprintln!("{e}"),
        }
    } else if flag(args, "--show") {
        let label = if tournament { "tournament" } else { "free" };
        let path: String = arg(args, "--tree", format!("../data/trees/ptree-{label}.txt"));
        match Tree::load(&path, tree_opts(args)) {
            Ok(t) => {
                for l in t.show(arg(args, "--show-depth", 4), arg(args, "--show-per", 12)) {
                    println!("{l}");
                }
            }
            Err(e) => eprintln!("{e}"),
        }
    } else {
        solve(args, threads, tournament);
    }
}

fn moves_text(m: &[usize]) -> String {
    root_moves_text(m)
}

/// Removes the tree's lock file when the run ends (however it ends, short of the process being killed).
struct Lock(String);

impl Drop for Lock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn solve(args: &[String], threads: usize, tournament: bool) {
    let label = if tournament { "tournament" } else { "free" };
    let tree_path: String = arg(args, "--tree", format!("../data/trees/ptree-{label}.txt"));
    // the proofs and log belong to this tree (not to every tree of the rule): named after it
    let stem = tree_path.strip_suffix(".txt").unwrap_or(&tree_path).to_string();
    let proofs_path: String = arg(args, "--proofs", format!("{stem}-proofs.bin"));
    let out_path: String = arg(args, "--out", format!("../data/ptree-{label}.js"));
    let log_path: String = arg(args, "--log", format!("{stem}.log"));
    let stop_path: String = arg(args, "--stop-file", format!("{tree_path}.stop"));
    let seconds: f64 = arg(args, "--seconds", 3600.0);
    let save_every: f64 = arg(args, "--save-every", 300.0);
    let proofs_every: f64 = arg(args, "--proofs-every", 1800.0);
    let max_jobs: u64 = arg(args, "--max-jobs", 0u64);
    // on a resume: AND nodes with at least this many fresh explicit replies get their pass proof replayed again
    let rereplay: usize = arg(args, "--rereplay-wide", 50usize);
    let resumed = flag(args, "--resume");
    let o = tree_opts(args);
    let t_start = Instant::now();
    let logf = Mutex::new(std::fs::OpenOptions::new().create(true).append(true).open(&log_path).ok());
    let log = |s: &str| {
        let line = format!("[{:8.1} s] {s}", t_start.elapsed().as_secs_f64());
        eprintln!("{line}");
        if let Some(f) = logf.lock().unwrap().as_mut() {
            let _ = writeln!(f, "{line}");
        }
    };
    log(&format!("command: {}", std::env::args().collect::<Vec<_>>().join(" ")));
    log(&format!("tree options: {o:?}"));
    // infinite-board mode (src/ib.rs): an EXPLORATION run under assumptions; its proofs (lattice keys, skipped
    // replies) must never reach data/trees or mix with board-keyed proofs files
    let ib = pente_core::ib::get();
    if ib.active() {
        for p in [&tree_path, &proofs_path, &out_path, &log_path] {
            if p.replace('\\', "/").to_ascii_lowercase().contains("data/trees") {
                eprintln!("--near / --lattice-sym runs are EXPLORATION: give --tree, --proofs, --out and --log outside data/trees ({p})");
                std::process::exit(2);
            }
        }
        if ib.lattice && !ib.merge_only && flag(args, "--seed-proofs") {
            eprintln!("--lattice-sym without --lattice-merge-only does not take --seed-proofs: those files hold board-canonical keys (merge-only keys are board-canonical too)");
            std::process::exit(2);
        }
        log(&format!("EXPLORATION run (infinite-board mode B1, docs/lab/ASSUMPTIONS.md): {ib:?}; not a proof"));
    }
    let gb: f64 = arg(args, "--tt-gb", 2.0);
    let tt = Table::with_bytes((gb * (1u64 << 30) as f64) as usize);
    if cfg!(feature = "tt16") || tt.layout().1 {
        let (lay, large) = tt.layout();
        eprintln!("table: {:.2} GB, {lay}{}", tt.bytes() as f64 / (1u64 << 30) as f64, if large { ", large pages" } else { "" });
    }
    let tree = if flag(args, "--resume") {
        // read once: the hygiene gate hashes the bytes that were parsed
        let (mut t, tree_bytes) = match Tree::load_with_bytes(&tree_path, o.clone()) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("cannot resume: {e}");
                std::process::exit(2);
            }
        };
        let root_ok = args.iter().position(|a| a == "--root").and_then(|i| args.get(i + 1)).is_none_or(|r| r.split([' ', ',']).filter_map(parse_root_move).collect::<Vec<_>>() == t.root_moves);
        if !root_ok || t.tournament != tournament {
            eprintln!("{tree_path} is the tree of \"{}\" ({} rule), not of this --root / rule (--free)", moves_text(&t.root_moves), if t.tournament { "tournament" } else { "free" });
            std::process::exit(2);
        }
        // hygiene (`Tree::resume_hygiene`): the tree's proofs (put into the table below) and its reply accounting
        // rest on the mode it was grown in, and on the uncertified modes it records (Gomoku mode, proof transfer):
        // a run without infinite-board options resumes only a strict or whitelisted tree, and a tree on uncertified
        // modes only with --load-proofs-uncertified (or this run's jobs in such a mode); the table takes both
        match t.resume_hygiene(&tree_bytes, &tt, flag(args, "--load-proofs-uncertified")) {
            Ok(a) => {
                log(&format!("tree {tree_path}: {}", pente_core::hygiene::admit_text(t.file_mode, &a)));
                if t.file_mode.is_none() {
                    log(&format!("WARNING: {tree_path} will be rewritten with a mode tag: builds before hygiene (fast8.exe and older) can no longer resume it"));
                }
                if t.uncertified != 0 {
                    log(&format!("tree {tree_path}: rests on UNCERTIFIED modes ({}); this run's files are marked the same", pente_core::dfpn::uncertified_names(t.uncertified)));
                }
            }
            Err(e) => {
                eprintln!("cannot resume: {tree_path} {e}");
                std::process::exit(2);
            }
        }
        if !flag(args, "--no-load-proofs") && std::path::Path::new(&proofs_path).exists() {
            // proofs in the table are trusted: only this tree's own file, saved by this engine epoch and rule
            if let Err(e) = check_proofs_meta(&proofs_path, t.tournament, t.attacker) {
                eprintln!("cannot resume with these proofs: {e}; add --no-load-proofs to resume without them");
                std::process::exit(2);
            }
            match load_tree_proofs(&tt, &proofs_path, t.tournament) {
                Ok(r) => {
                    log(&format!("loaded {proofs_path}: {r}"));
                    if r.mode.is_none() {
                        log(&format!("WARNING: {proofs_path} will be rewritten with a mode tag: builds before hygiene (fast8.exe and older) can no longer load it"));
                    }
                    if !r.complete {
                        log("WARNING: a partial proofs file: its proofs answer \"proven\" but are replayed as templates only as move hints (not at all with --no-loaded-hints)");
                    }
                }
                Err(e) => {
                    eprintln!("cannot load {proofs_path}: {e}; add --no-load-proofs to resume without them");
                    std::process::exit(2);
                }
            }
        } else if !flag(args, "--no-load-proofs") {
            log(&format!("no proofs file at {proofs_path}: resuming with an empty table"));
        }
        // the tree's own proofs (through children) as templates, whatever the table lost
        let n = t.put_tree_proofs(&tt);
        log(&format!("{n} tree proofs written to the table"));
        let (nn, np, nl, ne, _) = t.counts();
        log(&format!("resumed {tree_path}: root {} ({}), {nn} nodes, {np} proven, {ne} expanded, {nl} open leaves, {} jobs so far", moves_text(&t.root_moves), t.root_status(), t.jobs));
        t
    } else {
        if std::path::Path::new(&tree_path).exists() && !flag(args, "--overwrite") {
            eprintln!("{tree_path} exists: add --resume to continue it, or --overwrite to start a new tree there");
            std::process::exit(2);
        }
        let root_s: String = arg(args, "--root", "K10".to_string());
        let rm: Vec<usize> = root_s.split([' ', ',']).filter(|x| !x.is_empty()).map(|x| parse_root_move(x).unwrap_or_else(|| panic!("bad cell {x}"))).collect();
        let attacker: u8 = arg(args, "--attacker", 1);
        match Tree::new(&rm, tournament, attacker, o.clone()) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("bad root: {e}");
                std::process::exit(2);
            }
        }
    };
    // --seed-proofs "A,B,...": proofs files of other runs (dfpn-opening's, say), loaded into the table before the
    // jobs, as `dfpn-opening --load-proofs` loads its own: this proof epoch only, unless --proofs-assume-epoch N
    // (format 2 files the user knows were written after the last soundness fix) or --load-proofs-any-epoch;
    // files marked uncertified are refused. Their proofs are trusted like the tree's own, and from then on are
    // saved in this tree's proofs file; `--verify` re-checks whatever a final proof leans on.
    let seed: String = arg(args, "--seed-proofs", String::new());
    for p in seed.split(',').map(str::trim).filter(|x| !x.is_empty()) {
        let mut lo = crate::cmds7::load_opts(args, tournament);
        lo.uncertified = false;
        match tt.load_proofs_with(p, lo) {
            Ok(r) => log(&format!("seeded the table from {p}: {r}")),
            Err(e) => {
                eprintln!("cannot seed from {p}: {e}");
                std::process::exit(2);
            }
        }
    }
    log(&format!("this run's files are tagged {} (hygiene: its mode and what it loaded)", pente_core::hygiene::mode_line(tt.save_mode())));
    log(&format!(
        "root {} ({label} rule), Player {} attacks, {} to move; {threads} threads, table {:.1} GB, {seconds:.0} s; tree {tree_path}, proofs {proofs_path}, summary {out_path}",
        moves_text(&tree.root_moves),
        tree.attacker,
        if tree.nodes[0].or { "attacker" } else { "defender" },
        tt.bytes() as f64 / (1u64 << 30) as f64
    ));
    // taken last, so no early exit (which skips destructors) leaves it behind
    let lock_path = format!("{tree_path}.lock");
    let _lock = match std::fs::OpenOptions::new().write(true).create_new(true).open(&lock_path) {
        Ok(mut f) => {
            let _ = writeln!(f, "pid {} started {}", std::process::id(), crate::cmds2::today());
            Lock(lock_path.clone())
        }
        Err(e) => {
            eprintln!("{lock_path}: {e}: another run may be using this tree (delete the lock file if none is)");
            std::process::exit(2);
        }
    };
    let mut tree = tree;
    if flag(args, "--resume") && !flag(args, "--no-table-sweep") {
        // every open node the table now decides (a seeded hedge proof deep in the tree), not only those on the
        // lines the search will pick (`Tree::close_all_from_table`)
        let (w, l) = tree.close_all_from_table(&tt);
        log(&format!("table sweep: {w} open nodes proven and {l} disproved by the table; root {}", tree.root_status()));
    }
    if flag(args, "--dag") {
        // transposition merging (off by default): a new child whose position is owned elsewhere in the tree
        // becomes an alias of that node
        tree.enable_dag(flag(args, "--dag-max"));
        log(&format!("--dag: transposition merging on ({:?} aliases made from the loaded tree)", tree.dag_stats()));
    }
    let (rule_t, att) = (tree.tournament, tree.attacker);
    let tree = Mutex::new(tree);
    let stop = AtomicBool::new(false);
    let done = AtomicBool::new(false);
    // the re-replay holds the tree: no periodic save meanwhile (the stop file and the deadline are still watched)
    let rereplaying = AtomicBool::new(false);
    // the tree is saved every `save_every` seconds, the proofs (all of them: hundreds of MB on a long run) at
    // most every `proofs_every` seconds, and both at the end
    let save = |final_save: bool, with_proofs: bool| {
        let ts = Instant::now();
        let (text, js, status) = {
            let mut t = tree.lock().unwrap();
            // the mode tag and uncertified flags the tree's proofs rest on: the table's (one source of truth)
            t.mode |= tt.save_mode();
            t.uncertified |= tt.uncertified();
            let extra = format!(
                ",\"threads\":{threads},\"tableGB\":{gb:.1},\"runSeconds\":{:.0},\"final\":{final_save},\"mode\":\"{}\"",
                t_start.elapsed().as_secs_f64(),
                pente_core::hygiene::mode_line(t.mode)
            );
            (t.to_text(), t.summary_json(&crate::cmds2::today(), &extra), t.root_status())
        };
        if let Err(e) = write_synced(&tree_path, text.as_bytes()) {
            log(&format!("cannot write {tree_path}: {e}"));
        }
        if let Err(e) = write_synced(&out_path, format!("window.PENTE_PTREE = {js};\n").as_bytes()) {
            log(&format!("cannot write {out_path}: {e}"));
        }
        let proofs = if with_proofs {
            match save_tree_proofs(&tt, &proofs_path, rule_t, att) {
                Ok(r) => format!(" and {} proofs ({})", r.saved, if r.complete { "complete" } else { "partial" }),
                Err(e) => {
                    log(&format!("cannot write {proofs_path}: {e}"));
                    " (proofs NOT saved)".to_string()
                }
            }
        } else {
            String::new()
        };
        log(&format!("saved the tree ({status}){proofs} in {:.1} s", ts.elapsed().as_secs_f64()));
    };
    std::thread::scope(|s| {
        s.spawn(|| {
            let (mut last_save, mut last_proofs) = (Instant::now(), Instant::now());
            while !done.load(Ordering::Relaxed) {
                std::thread::sleep(Duration::from_millis(500));
                if t_start.elapsed().as_secs_f64() >= seconds && !stop.load(Ordering::Relaxed) {
                    log("time is up: stopping");
                    stop.store(true, Ordering::Relaxed);
                }
                if std::path::Path::new(&stop_path).exists() && !stop.load(Ordering::Relaxed) {
                    log(&format!("{stop_path} found: stopping"));
                    let _ = std::fs::remove_file(&stop_path);
                    stop.store(true, Ordering::Relaxed);
                }
                if last_save.elapsed().as_secs_f64() >= save_every && !stop.load(Ordering::Relaxed) && !rereplaying.load(Ordering::Relaxed) {
                    let with_proofs = last_proofs.elapsed().as_secs_f64() >= proofs_every;
                    save(false, with_proofs);
                    last_save = Instant::now();
                    if with_proofs {
                        last_proofs = Instant::now();
                    }
                }
            }
        });
        if resumed && rereplay > 0 && !stop.load(Ordering::Relaxed) {
            // after the proofs (the tree's own, the seeds) are loaded and the tree proofs put back: AND nodes
            // expanded while their pass proof could not be replayed (a LOADED one before replays took them as move
            // hints) get it replayed into their fresh explicit replies, single-threaded, before the workers start
            rereplaying.store(true, Ordering::Relaxed);
            // replays recurse as deep as the jobs' df-pn (max depth 60, continuous-four tests at the leaves): on a
            // thread with the workers' stack (`ptree::run`), not the main thread's (1 MB on Windows)
            let (tree, tt, stop, o, log) = (&tree, &tt, &stop, &o, &log);
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, move || {
                    let mut t = tree.lock().unwrap();
                    let mut d = Dfpn::new(tt, att, o.job.clone());
                    d.stop = Some(stop);
                    if let Some(b) = o.memo_bits {
                        d.memo_bits = b;
                    }
                    if let Some(g) = o.giveup {
                        d.giveup = g;
                    }
                    let t0 = Instant::now();
                    log(&format!("re-replay: pass proofs into AND nodes with at least {rereplay} fresh explicit replies (loaded hints {})", if d.loaded_hints() { "on" } else { "off" }));
                    let (n, k) = t.rereplay_wide(&mut d, tt, rereplay, o.giveup.unwrap_or((12, 3)), o.replay_budget, stop, log);
                    let (nn, np, nl, ne, _) = t.counts();
                    log(&format!(
                        "re-replay done: {n} AND nodes, {k} replies proven, {} MID calls, {:.1} s; root {} (pn {} dn {}), {nn} nodes, {np} proven, {ne} expanded, {nl} open leaves",
                        d.stats.mid_calls,
                        t0.elapsed().as_secs_f64(),
                        t.root_status(),
                        t.nodes[0].pn,
                        t.nodes[0].dn
                    ));
                })
                .expect("spawn the re-replay")
                .join()
                .expect("the re-replay panicked");
            rereplaying.store(false, Ordering::Relaxed);
        }
        let ctl = Ctl { stop: &stop, max_jobs, log: &log };
        pente_core::ptree::run(&tree, &tt, threads, &ctl);
        done.store(true, Ordering::Relaxed);
    });
    save(true, true);
    if o.job.twin_replay {
        log(&pente_core::twin::summary());
    }
    let t = tree.lock().unwrap();
    let (nn, np, nl, ne, _) = t.counts();
    let r = &t.nodes[0];
    println!(
        "root {} ({label} rule): {} (pn {} dn {}); {nn} nodes, {np} proven, {ne} open expanded, {nl} open leaves; {} jobs, {} MID calls in total; {:.0} s this run",
        moves_text(&t.root_moves),
        t.root_status(),
        r.pn,
        r.dn,
        t.jobs,
        t.calls,
        t_start.elapsed().as_secs_f64()
    );
    // the mode this result rests on (hygiene): its own line, so the root line stays as scripts parse it
    println!("mode {}", pente_core::hygiene::mode_line(t.mode | tt.save_mode()));
    if let Some((made, now, owners)) = t.dag_stats() {
        println!("dag: {made} aliases made this run, {now} aliases of {owners} owners in the tree");
    }
    if let Some(r) = pente_core::ib::report() {
        println!("{r}");
    }
    if o.job.own_child || o.job.replay_repair > 0 {
        let l = pente_core::dfpn::replay_fix_report();
        println!("{l}");
        log(&l);
    }
    if o.job.b14 > 0 {
        let l = pente_core::dfpn::b14_report();
        println!("{l}");
        log(&l);
    }
    #[cfg(feature = "qmemo-stats")]
    for l in pente_core::qmemo::report() {
        println!("{l}");
        log(&l);
    }
    #[cfg(feature = "vleaf-stats")]
    for l in pente_core::threat::vleaf_report() {
        println!("{l}");
        log(&l);
    }
    let mp = t.most_proving();
    println!("most-proving line: {}", mp.iter().skip(1).map(|&i| format!("{} ({} {})", t.line(i).rsplit(' ').next().unwrap_or(""), t.nodes[i as usize].pn, t.nodes[i as usize].dn)).collect::<Vec<_>>().join(" "));
    for l in t.show(3, 10) {
        println!("{l}");
    }
    // lab (G1): attacker nodes the top tree proved, with their proven child, for the label dump
    #[cfg(feature = "labels")]
    for (i, n) in t.nodes.iter().enumerate() {
        if n.or && n.pn == 0 {
            if let Some(&c) = n.children.iter().find(|&&c| t.nodes[c as usize].pn == 0 && t.nodes[c as usize].mv != PASS) {
                pente_core::dfpn::labels::tree_proof(&t.position(i as u32), t.attacker, t.nodes[c as usize].mv);
            }
        }
    }
}

/// `--box-check W` (A9's check, one level of B19's CEGAR; docs/lab/box-check.md): walks the proof of a box run
/// (`--box W --box-p2`) along its own moves (`--hints FILE`, the run's proofs file: Player 1's best move at each
/// Player 1 node, the prover's VCF where a line ended in a continuous-four win) and, at every Player 2 node,
/// lists the replies as the jobs do without the box and with it. The replies both lists hold are walked (they are
/// the box proof's); each reply only the box dropped gets a df-pn job of the jobs' settings (`--box-check-nodes`
/// MID calls, default 20000) on a table seeded with the box run's proofs. With `--box W --box-p2` on the command
/// line those jobs keep the box (one more CEGAR level); without it they use the full rules (A1 with `--near`).
/// Exploration only: it counts, it certifies nothing.
fn box_check(args: &[String], tournament: bool) {
    use pente_core::dfpn::table_key;
    use pente_core::threat::Vcf;
    use pente_core::unfold::{Hints, hint};
    let w: i32 = arg(args, "--box-check", 7);
    let path: String = arg(args, "--tree", String::new());
    let t = Tree::load(&path, tree_opts(args)).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(2);
    });
    let hp: String = arg(args, "--hints", String::new());
    let (hints, read) = Hints::load(&[hp.as_str()], tournament).unwrap_or_else(|e| {
        eprintln!("cannot load hints: {e}");
        std::process::exit(2);
    });
    eprintln!("box-check: hints from {hp}: {}", read[0]);
    let budget: u64 = arg(args, "--box-check-nodes", 20_000u64);
    let max_depth: usize = arg(args, "--box-check-depth", 80usize);
    let tt = Table::with_bytes((arg(args, "--tt-gb", 1.0f64) * (1u64 << 30) as f64) as usize);
    // the table is seeded with the box run's proofs, which a job then trusts: right for one more CEGAR level (box
    // on), not for a full-rules check, which takes `--box-check-fresh` (an empty table: the jobs re-prove all)
    let fresh = flag(args, "--box-check-fresh");
    if !fresh {
        if let Err(e) = tt.load_proofs_with(&hp, pente_core::dfpn::LoadOpts { tournament: Some(tournament), any_epoch: true, assume_epoch: None, uncertified: true, hints_only: false }) {
            eprintln!("cannot seed the table from {hp}: {e} (or --box-check-fresh for an empty table)");
            std::process::exit(2);
        }
    }
    let job = tree_opts(args).job;
    let boxed = pente_core::ib::get().box_w > 0;
    #[derive(Default)]
    struct St {
        positions: u64,
        p2_nodes: u64,
        p2_with_drops: u64,
        kept_walked: u64,
        dropped: u64,
        proven: u64,
        disproved: u64,
        open: u64,
        mid: u64,
        nohint: u64,
        depth_cap: u64,
        fails: Vec<String>,
    }
    struct W<'a> {
        att: u8,
        w: i32,
        budget: u64,
        max_depth: usize,
        hints: &'a Hints,
        d: Dfpn<'a>,
        walk_d: Dfpn<'a>,
        vcf: Vcf,
        seen: std::collections::HashSet<u64>,
        path: Vec<usize>,
        st: St,
    }
    impl W<'_> {
        fn walk(&mut self, q: &mut Position) {
            let att = self.att;
            if q.winner != 0 || !self.seen.insert(table_key(q, att)) {
                return;
            }
            self.st.positions += 1;
            if self.path.len() >= self.max_depth {
                self.st.depth_cap += 1;
                return;
            }
            if q.to_move == att {
                if q.winning_move(att).is_some() {
                    return;
                }
                let m = match hint(self.hints, q, att) {
                    Some(m) => m,
                    None => match self.vcf.solve(q, 20).and_then(|l| l.first().copied()).filter(|&m| q.is_legal(m)) {
                        Some(m) => m,
                        None => {
                            self.st.nohint += 1;
                            return;
                        }
                    },
                };
                self.path.push(m);
                q.make(m);
                self.walk(q);
                q.undo();
                self.path.pop();
            } else {
                self.st.p2_nodes += 1;
                let (without, with, _kind) = self.walk_d.box_lists(q, self.w);
                let dropped: Vec<u16> = without.iter().copied().filter(|r| !with.contains(r)).collect();
                if !dropped.is_empty() {
                    self.st.p2_with_drops += 1;
                }
                for r in with {
                    self.st.kept_walked += 1;
                    self.path.push(r as usize);
                    q.make(r as usize);
                    self.walk(q);
                    q.undo();
                    self.path.pop();
                }
                for r in dropped {
                    self.st.dropped += 1;
                    q.make(r as usize);
                    let c0 = self.d.stats.mid_calls;
                    self.d.limit = c0 + self.budget;
                    let res = if q.winner == 3 - att { Some(false) } else { self.d.solve(q) };
                    self.st.mid += self.d.stats.mid_calls - c0;
                    q.undo();
                    match res {
                        Some(true) => self.st.proven += 1,
                        other => {
                            if other == Some(false) {
                                self.st.disproved += 1;
                            } else {
                                self.st.open += 1;
                            }
                            if self.st.fails.len() < 30 {
                                let line = self.path.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
                                self.st.fails.push(format!("[{line}] {}: {}", cell_name(r as usize), if other == Some(false) { "disproved" } else { "open" }));
                            }
                        }
                    }
                }
            }
        }
    }
    let t0 = Instant::now();
    let st = std::thread::Builder::new()
        .stack_size(512 << 20)
        .spawn_scoped_compat(|| {
            let mut wk = W {
                att: t.attacker,
                w,
                budget,
                max_depth,
                hints: &hints,
                d: Dfpn::new(&tt, t.attacker, job.clone()),
                walk_d: Dfpn::new(&tt, t.attacker, job.clone()),
                vcf: Vcf::new(100_000),
                seen: Default::default(),
                path: Vec::new(),
                st: St::default(),
            };
            let mut q = t.position(0);
            wk.walk(&mut q);
            wk.st
        });
    let s = st;
    println!(
        "{path}: box-check {w} (dropped replies proved {}, {}): {} positions walked, {} Player 2 nodes ({} with replies the box dropped), {} kept replies walked; {} dropped replies: {} proven, {} disproved, {} open within {budget} MID calls each; {} MID calls on them; {} Player 1 nodes without a hint, {} at the depth cap; {:.1} s",
        if boxed { "with the box still on" } else { "without the box" },
        if fresh { "on an empty table" } else { "on a table seeded with the box run's proofs" },
        s.positions,
        s.p2_nodes,
        s.p2_with_drops,
        s.kept_walked,
        s.dropped,
        s.proven,
        s.disproved,
        s.open,
        s.mid,
        s.nohint,
        s.depth_cap,
        t0.elapsed().as_secs_f64()
    );
    for f in &s.fails {
        println!("FAILED: {f}");
    }
}

/// Runs `f` on a thread with the builder's stack and returns its result (borrows allowed, as `thread::scope`).
trait SpawnScopedCompat {
    fn spawn_scoped_compat<T: Send, F: FnOnce() -> T + Send>(self, f: F) -> T;
}

impl SpawnScopedCompat for std::thread::Builder {
    fn spawn_scoped_compat<T: Send, F: FnOnce() -> T + Send>(self, f: F) -> T {
        std::thread::scope(|s| self.spawn_scoped(s, f).expect("spawn").join().expect("box-check thread"))
    }
}

/// `--verify --sample-walks N` (with `--unfold-proofs`): N sampled lines from tree node `i` (`Unfold::walk`:
/// the prover's attacker moves, pseudo-random defender replies, the zone-free checker within --unfold-nodes MID
/// calls at every position), on `c.threads` threads with a checker table each. A sanity check of A6 (zones):
/// it counts how the lines end, in particular the ones that left the prover's files (a reply the zones left out);
/// a defender win or a checker disproof is printed in full. It verifies nothing.
fn sample_walks(t: &Tree, i: u32, c: &CheckOpts, walks: usize, depth: usize, seed: u64, resist: f64, path: &str) {
    use pente_core::unfold::{Unfold, Walk, WalkEnd};
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
    let Some(h) = &c.hints else {
        eprintln!("--sample-walks needs --unfold-proofs (the prover's moves)");
        std::process::exit(2);
    };
    let start = t.position(i);
    let att = t.attacker;
    println!(
        "{path}: {walks} sampled walks from [{}], at most {depth} plies, checker within {} MID calls a position, seed {seed}, resisting replies at {resist} of the defender nodes, {} threads",
        t.line(i),
        c.unfold_nodes,
        c.threads.max(1)
    );
    let t0 = Instant::now();
    let next = AtomicUsize::new(0);
    let out: std::sync::Mutex<Vec<(usize, Walk)>> = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..c.threads.max(1) {
            std::thread::Builder::new()
                .stack_size(256 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let k = next.fetch_add(1, Relaxed);
                        if k >= walks {
                            break;
                        }
                        // a fresh checker per walk: walks do not inherit each other's work, so the tallies do not
                        // depend on the threads or their scheduling
                        let own = pente_core::dfpn::Table::with_bytes(c.table_bytes);
                        let mut u = Unfold::new(att, c, &own, h);
                        let w = u.walk(&mut start.clone(), depth, seed.wrapping_mul(1_000_003).wrapping_add(k as u64), resist);
                        let mut o = out.lock().unwrap();
                        o.push((k, w));
                        let d = o.len();
                        if d % 100 == 0 || d == walks {
                            eprintln!("walks: {d}/{walks}, {:.0} s", t0.elapsed().as_secs_f64());
                        }
                    }
                })
                .expect("spawn walker");
        }
    });
    let mut v = out.into_inner().unwrap();
    v.sort_by_key(|x| x.0);
    let ends = [WalkEnd::Won, WalkEnd::Proved, WalkEnd::Disproved, WalkEnd::DefenderWon, WalkEnd::Open, WalkEnd::NoMove];
    for (title, off) in [("all walks", None), ("walks that left the prover's files", Some(true)), ("walks inside the files", Some(false))] {
        let sel: Vec<&Walk> = v.iter().map(|x| &x.1).filter(|w| off.is_none_or(|o| (w.off_file > 0) == o)).collect();
        if sel.is_empty() {
            println!("{title}: none");
            continue;
        }
        let counts: Vec<String> = ends.iter().map(|e| format!("{e:?} {}", sel.iter().filter(|w| w.end == *e).count())).collect();
        let plies = sel.iter().map(|w| w.plies).sum::<usize>() as f64 / sel.len() as f64;
        let calls = sel.iter().map(|w| w.calls).sum::<u64>();
        let resisted = sel.iter().map(|w| w.resisted).sum::<usize>();
        let maxp = sel.iter().map(|w| w.plies).max().unwrap_or(0);
        println!("{title} ({}): {}; {plies:.1} plies on average (deepest {maxp}), {resisted} resisting replies; {calls} checker calls", sel.len(), counts.join(", "));
    }
    let mut ph = std::collections::BTreeMap::new();
    for (_, w) in &v {
        *ph.entry(w.plies).or_insert(0usize) += 1;
    }
    println!("walks by plies: {}", ph.iter().map(|(k, n)| format!("{k}:{n}")).collect::<Vec<_>>().join(" "));
    let firsts: Vec<usize> = v.iter().filter_map(|x| x.1.first_off).collect();
    if !firsts.is_empty() {
        let mut hist = std::collections::BTreeMap::new();
        for f in firsts {
            *hist.entry(f).or_insert(0usize) += 1;
        }
        println!("first move off the files at ply: {}", hist.iter().map(|(k, n)| format!("{k}:{n}")).collect::<Vec<_>>().join(" "));
    }
    for (k, w) in &v {
        if matches!(w.end, WalkEnd::Disproved | WalkEnd::DefenderWon | WalkEnd::NoMove) {
            println!("walk {k} {:?} after {} plies ({} off the files): {}", w.end, w.plies, w.off_file, w.line);
        }
    }
    let shown = v.iter().filter(|x| x.1.end == WalkEnd::Open).take(10);
    for (k, w) in shown {
        println!("walk {k} Open after {} plies ({} off the files): {}", w.plies, w.off_file, w.line);
    }
    println!("sampled in {:.0} s; this verifies nothing (a sanity check)", t0.elapsed().as_secs_f64());
}

fn verify(args: &[String], threads: usize, tournament: bool) {
    // hygiene: the checker must not inherit infinite-board options (ib::get reads the command line)
    if let Err(e) = pente_core::hygiene::refuse_ib_flags(args) {
        eprintln!("dfpn-tree --verify {e}");
        std::process::exit(2);
    }
    debug_assert!(!pente_core::ib::get().active());
    let label = if tournament { "tournament" } else { "free" };
    let path: String = arg(args, "--tree", format!("../data/trees/ptree-{label}.txt"));
    let t = match Tree::load(&path, tree_opts(args)) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    };
    eprintln!(
        "verify: tree {path}: mode {}{} (checked on the real board, whatever it was grown under)",
        pente_core::hygiene::mode_text(t.file_mode),
        if t.uncertified != 0 { format!(", grown on uncertified modes ({})", pente_core::dfpn::uncertified_names(t.uncertified)) } else { String::new() }
    );
    let mut c = CheckOpts::new(arg(args, "--check-width", 10), arg(args, "--check-widen", 5), arg(args, "--check-nodes", 200_000u64));
    // the checker's continuous fours: fours-only (independent of the jobs' capture-threat VCF) unless asked
    if flag(args, "--check-capture-threats") {
        c.opts.capture_threats = true;
    }
    c.threads = threads;
    c.progress = true;
    // a second pass over the positions an earlier pass printed as "not confirmed: ..." (one per line, the prefix
    // optional), with a larger --check-nodes
    let only_file: String = arg(args, "--only-file", String::new());
    if !only_file.is_empty() {
        let text = std::fs::read_to_string(&only_file).unwrap_or_else(|e| {
            eprintln!("{only_file}: {e}");
            std::process::exit(2);
        });
        c.only = text.lines().map(|l| l.trim().trim_start_matches("not confirmed:").trim().to_string()).filter(|l| !l.is_empty()).collect();
    }
    c.table_bytes = arg(args, "--check-mb", 256usize) << 20;
    // the unfolding verifier (pente_core::unfold), off unless --unfold-proofs: a position the checker does not
    // re-prove within --check-nodes is checked as an explicit proof tree along the prover's moves, read from the
    // prover's proofs files ("FILE,FILE", read-only: 8 bytes a proof in a sorted array, or with --unfold-gb G in
    // a table of G GB, which drops proofs when too small) and used as move hints only: --unfold-depth plies
    // (default 10), at most --unfold-max positions per task (default 300000), every leaf re-proved by the checker
    // within --unfold-nodes MID calls (default 50000)
    let unfold_proofs: String = arg(args, "--unfold-proofs", String::new());
    let unfold_files: Vec<&str> = unfold_proofs.split(',').map(str::trim).filter(|x| !x.is_empty()).collect();
    if !unfold_files.is_empty() {
        use pente_core::unfold::Hints;
        let tl = Instant::now();
        let loaded = if args.iter().any(|a| a == "--unfold-gb") {
            let gb: f64 = arg(args, "--unfold-gb", 6.0);
            Hints::load_table(&unfold_files, (gb * (1u64 << 30) as f64) as usize, tournament).map(|(h, r)| (h, r.iter().map(|x| x.to_string()).collect::<Vec<_>>()))
        } else {
            // --sample-walks: moveless proofs kept too, to tell "never stored" from "proved by continuous fours"
            Hints::load_with(&unfold_files, tournament, arg(args, "--sample-walks", 0usize) > 0).map(|(h, r)| (h, r.iter().map(|x| x.to_string()).collect::<Vec<_>>()))
        };
        match loaded {
            Ok((h, read)) => {
                for (p, r) in unfold_files.iter().zip(&read) {
                    eprintln!("unfold: hints from {p}: {r}");
                }
                eprintln!("unfold: hints {h:?}, loaded in {:.0} s", tl.elapsed().as_secs_f64());
                c.hints = Some(h);
            }
            Err(e) => {
                eprintln!("cannot load the unfolding's hints: {e}");
                std::process::exit(2);
            }
        }
        c.unfold_depth = arg(args, "--unfold-depth", 10usize);
        c.unfold_max = arg(args, "--unfold-max", 300_000usize);
        c.unfold_nodes = arg(args, "--unfold-nodes", 50_000u64);
    }
    let line: String = arg(args, "--node", String::new());
    let Some(i) = t.find(&line) else {
        eprintln!("{path}: no node at [{line}]");
        std::process::exit(2);
    };
    let walks: usize = arg(args, "--sample-walks", 0usize);
    if walks > 0 {
        sample_walks(&t, i, &c, walks, arg(args, "--walk-depth", 40usize), arg(args, "--walk-seed", 0u64), arg(args, "--walk-resist", 0.0f64), &path);
        return;
    }
    let t0 = Instant::now();
    let r = t.verify_at(i, &c);
    if !r.root_proven {
        println!("{path}: node [{}] is not proven; nothing to verify", t.line(i));
        println!("NOT VERIFIED");
        std::process::exit(1);
    }
    println!(
        "{path}: checking the proof of [{}] (continuous fours in the checker: {})",
        t.line(i),
        if c.opts.capture_threats { "with capture threats, as the jobs' (--check-capture-threats)" } else { "fours only" }
    );
    if c.hints.is_some() {
        println!(
            "{path}: positions not re-proved directly were unfolded along the prover's moves (--unfold-proofs): {} plies, at most {} positions per position checked, every reply at every defender node, every leaf re-proved by the checker within {} MID calls",
            c.unfold_depth, c.unfold_max, c.unfold_nodes
        );
    }
    println!(
        "{path}: {} OR and {} AND nodes in the proof; {} legal replies at the AND nodes, {} explicit in the tree; {} positions re-proved by the zone-free checker out of {}; {} not within its budget; {} replies win at once for the defender; {:.1} s",
        r.or_nodes,
        r.and_nodes,
        r.replies,
        r.by_tree,
        r.confirmed,
        r.checked,
        r.unconfirmed.len(),
        r.refuted.len(),
        t0.elapsed().as_secs_f64()
    );
    println!(
        "{path}: checker MID calls {} (direct {}, unfolding {}); {} positions confirmed only by the unfolding",
        r.direct_mid + r.unfold_mid,
        r.direct_mid,
        r.unfold_mid,
        r.by_unfold
    );
    for l in r.refuted.iter().take(20) {
        println!("REFUTED: {l}");
    }
    for l in r.unconfirmed.iter().take(40) {
        println!("not confirmed: {l}");
    }
    if !c.only.is_empty() {
        // only part of the proof was given to the checker: never print VERIFIED for a partial pass
        let ok = r.root_proven && r.refuted.is_empty() && r.confirmed == r.checked && r.checked == c.only.len();
        println!(
            "{}: {} of the {} listed positions re-proved ({} found in the proof); this pass alone verifies nothing else",
            if ok { "LISTED POSITIONS RE-PROVED" } else { "LISTED POSITIONS NOT ALL RE-PROVED" },
            r.confirmed,
            c.only.len(),
            r.checked
        );
        if !ok {
            std::process::exit(1);
        }
    } else if r.verified() {
        println!("VERIFIED: the proof of [{}] holds at every AND node it was checked at", t.line(i));
    } else {
        println!("NOT VERIFIED");
        std::process::exit(1);
    }
}
