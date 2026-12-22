//! df-pn from the command line: one position, the benchmark, and the long run on the opening.
use crate::arg;
use crate::cmds2::par_map;
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::prove::ProveOpts;
use pente_core::rank::{HookStats, RankConfig, RankHook, Ranker};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

fn opts(args: &[String]) -> ProveOpts {
    let mut o = ProveOpts::default();
    o.attacker_width = arg(args, "--width", 6);
    o.threat_mode = args.iter().any(|a| a == "--threat");
    if o.threat_mode {
        eprintln!("{}", pente_core::threat::VCT_ZONE_WARNING);
        eprintln!("warning: proofs files this run saves (once a VCT zone was used) are marked uncertified and load only with --load-proofs-uncertified");
    }
    o.max_depth = arg(args, "--max-depth", 60);
    o.pass_proofs = !args.iter().any(|a| a == "--no-pass");
    o.pass_cost = arg(args, "--pass-cost", o.pass_cost);
    o.sim_budget = arg(args, "--sim-budget", 4000);
    o.probe_nodes = arg(args, "--probe", 5000);
    o.engine_plies = arg(args, "--engine-plies", 0);
    o.engine_nodes = arg(args, "--engine-nodes", o.engine_nodes);
    o.hidden_cands = arg(args, "--hidden-cands", 0);
    o.hidden_nodes = arg(args, "--hidden-nodes", 800);
    o.def_vcf_div = arg(args, "--def-vcf-div", 1);
    o.eval_init = arg(args, "--eval-init", 0);
    o.widen_step = arg(args, "--widen", 0);
    o.sim_siblings = arg(args, "--sim-siblings", 0);
    o.eps_div = arg(args, "--eps-div", 4);
    o.no_zone = args.iter().any(|a| a == "--no-zone");
    if args.iter().any(|a| a == "--no-must-defend") {
        o.must_defend = false;
    } else if args.iter().any(|a| a == "--must-defend") {
        o.must_defend = true;
    }
    o.must_defend_nodes = arg(args, "--must-defend-nodes", o.must_defend_nodes);
    o.keep_tactical = arg(args, "--keep-tactical", o.keep_tactical);
    // --zone-transfer N: 0 off, 1 strict, 2 the lemma's conditions (dfpn/zone.rs)
    o.zone_transfer = arg(args, "--zone-transfer", o.zone_transfer);
    if args.iter().any(|a| a == "--no-zone-transfer") {
        o.zone_transfer = 0;
    }
    if o.zone_transfer > 0 && !o.threat_mode {
        eprintln!("warning: --zone-transfer is an experiment (the transfer lemma's long checks have not run on this build): proofs files this run saves are marked uncertified and load only with --load-proofs-uncertified");
    }
    o.zone_budget = arg(args, "--zone-budget", o.zone_budget);
    if args.iter().any(|a| a == "--no-keep-tactical") {
        o.keep_tactical = 0;
    }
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
    // --wide-node BITS: wide-node bookkeeping in mid() (ProveOpts::wide_node; docs/lab/widenode.md), off by default
    o.wide_node = arg(args, "--wide-node", o.wide_node);
    // Gomoku mode (gomoku.rs): --gomoku 1 threat-space wins at attacker nodes, 2 their zones at quiet defender
    // nodes, 3 both; +4 local mode (defender captures allowed off the line, attacker-node wins only)
    o.gomoku = arg(args, "--gomoku", o.gomoku);
    o.gomoku_nodes = arg(args, "--gomoku-nodes", o.gomoku_nodes);
    o.gomoku_depth = arg(args, "--gomoku-depth", o.gomoku_depth);
    if o.gomoku != 0 {
        eprintln!("warning: --gomoku {} (Gomoku mode) is an experiment: proofs files this run saves are marked uncertified and load only with --load-proofs-uncertified", o.gomoku);
    }
    crate::cmds8::rzs_flags(&mut o, args);
    tss_opts(&mut o, args);
    // continuous-four node limits inside replays (0: --probe): `--replay-from`'s replay, and the pass stage's
    o.replay_probe = arg(args, "--replay-probe", o.replay_probe);
    o.pass_replay_probe = arg(args, "--pass-replay-probe", o.pass_replay_probe);
    // replays' step proofs never evict other proofs (the template's among them)
    o.replay_soft = args.iter().any(|a| a == "--replay-soft");
    // `dfpn` on a position reached by a defender reply: the attacker's nodes try the best move of the same
    // position without the reply's stone first (the pass proof's moves, from the table: `--load-proofs`)
    o.stone_hint = args.iter().any(|a| a == "--stone-hint");
    // mirror and shift twins (twin.rs; `dfpn --twin-test`)
    o.twin_replay = args.iter().any(|a| a == "--twin-replay");
    o.twin_hint = !args.iter().any(|a| a == "--twin-no-hint");
    o.twin_budget = arg(args, "--twin-budget", o.twin_budget);
    o.twin_max = arg(args, "--twin-max", o.twin_max);
    o.twin_orients = arg(args, "--twin-orients", o.twin_orients);
    o.twin_repair = arg(args, "--twin-repair", o.twin_repair);
    o.twin_sweep = arg(args, "--twin-sweep", o.twin_sweep);
    o.twin_reply_budget = arg(args, "--twin-reply-budget", o.twin_reply_budget);
    // B14 (as dfpn-tree reads it): a replay of a template built with --b14 must list the same replies
    o.b14 = arg(args, "--b14", o.b14);
    o.b14_nodes = arg(args, "--b14-nodes", o.b14_nodes);
    o.replay_repair_or = args.iter().any(|a| a == "--replay-repair-or");
    o
}

/// The threat-space pre-check's flags (`ProveOpts::tss`, tss.rs): `--tss BITS` (1 prove found lines by a
/// sub-search, 2 put their first move first, 4 gated by df-pn's threat moves, 8 dependent fours; 0 off, the
/// default), `--tss-nodes N`, `--tss-depth N`,
/// `--tss-width N`, `--tss-counter N`, `--tss-first N`, `--tss-verify N` (MID calls per pre-check).
pub fn tss_opts(o: &mut ProveOpts, args: &[String]) {
    o.tss = arg(args, "--tss", o.tss);
    o.tss_nodes = arg(args, "--tss-nodes", o.tss_nodes);
    o.tss_depth = arg(args, "--tss-depth", o.tss_depth);
    o.tss_width = arg(args, "--tss-width", o.tss_width);
    o.tss_counter = arg(args, "--tss-counter", o.tss_counter);
    o.tss_first = arg(args, "--tss-first", o.tss_first);
    o.tss_verify = arg(args, "--tss-verify", o.tss_verify);
}

/// The pass stage's replay settings: the failure memo's `--memo-bits N` (0: off) and `--memo-no-budget`
/// (memoize only failures with budget left), and the give-up rule `--sim-giveup N --sim-ratio R` (stop
/// replaying at a node after N tries with fewer than one in R replayed).
fn memo_flags(d: &mut Dfpn, args: &[String]) {
    d.memo_bits = arg(args, "--memo-bits", d.memo_bits);
    if args.iter().any(|a| a == "--memo-no-budget") {
        d.memo_budget = false;
    }
    d.giveup.0 = arg(args, "--sim-giveup", d.giveup.0);
    d.giveup.1 = arg(args, "--sim-ratio", d.giveup.1);
    gpu_order(d, args);
}

static RANKER: OnceLock<Option<Arc<Ranker>>> = OnceLock::new();

/// `--gpu-order` defaults: the best settings on the quiet bench (`dfpn-bench2`); on the tactical bench K = 3
/// proved one more than these (docs/solving-strategies.md)
const GPU_ORDER_PLIES: usize = 7;
const GPU_ORDER_MODE: &str = "split";

/// `--gpu-wait-ms` default: the benches and `dfpn` wait up to a minute, so that their results do not depend on
/// timing; `dfpn-opening` (a shared table and many threads, so not reproducible anyway) waits at most 1 s, so a
/// GPU slowed by another process stalls its search threads little (run() sets it).
static GPU_WAIT_DEFAULT_MS: AtomicU64 = AtomicU64::new(60_000);

fn gpu_wait_ms(args: &[String]) -> u64 {
    arg(args, "--gpu-wait-ms", GPU_WAIT_DEFAULT_MS.load(Ordering::Relaxed))
}

/// `--gpu-order-mode`: `split` (the default), `sort` or `borda` (rank.rs's modes 2, 0, 1); anything else stops
/// the run.
fn gpu_order_mode(args: &[String]) -> u8 {
    let m = arg(args, "--gpu-order-mode", GPU_ORDER_MODE.to_string());
    match m.as_str() {
        "split" => 2,
        "sort" => 0,
        "borda" => 1,
        _ => {
            eprintln!("--gpu-order-mode {m}: expected split, sort or borda");
            std::process::exit(2);
        }
    }
}

/// The playout ranking service of `--gpu-order` (rank.rs), started once per run, on the main thread before the
/// search threads (opening the GPU edits PATH to find NVRTC). Options: `--gpu-playouts N` per candidate (128),
/// `--gpu-cpu` (CPU playouts instead of the GPU, `--gpu-cpu-threads N`), `--gpu-batch N` children per launch,
/// `--gpu-seed S` (the playouts' seed; results are reproducible for a given seed). The service is one thread
/// more than `--threads` (mostly waiting on the GPU), and `--gpu-cpu` adds its `--gpu-cpu-threads`.
fn ranker(args: &[String]) -> Option<Arc<Ranker>> {
    RANKER
        .get_or_init(|| {
            if !args.iter().any(|a| a == "--gpu-order") {
                return None;
            }
            gpu_order_mode(args);
            let cfg = RankConfig {
                playouts: arg(args, "--gpu-playouts", 128),
                tournament: !args.iter().any(|a| a == "--free"),
                max_batch: arg(args, "--gpu-batch", 4096),
                cpu_threads: arg(args, "--gpu-cpu-threads", 1),
                seed: arg(args, "--gpu-seed", RankConfig::default().seed),
                ..Default::default()
            };
            let t0 = Instant::now();
            let (r, why) = Ranker::start(cfg, !args.iter().any(|a| a == "--gpu-cpu"));
            if let Some(w) = why {
                eprintln!("GPU unavailable ({w}): playout ordering runs on the CPU");
            }
            eprintln!(
                "playout ordering on {} ({:.1} s to start): {} playouts per candidate, attacker nodes within {} plies of the root, mode {}, wait {} ms",
                r.backend,
                t0.elapsed().as_secs_f64(),
                r.config().playouts,
                arg(args, "--gpu-order-plies", GPU_ORDER_PLIES),
                arg(args, "--gpu-order-mode", GPU_ORDER_MODE.to_string()),
                gpu_wait_ms(args)
            );
            Some(r)
        })
        .clone()
}

/// `--gpu-order`: attacker nodes fewer than `--gpu-order-plies K` (7) plies below the root reorder their best
/// 2 × width candidates by the attacker's playout score before the cut to the width. `--gpu-order-mode split`
/// (the default: sorted within the first `--hidden-cands` and within the rest, so the hidden-threat checks stay
/// on the static best; with `--hidden-cands 0` every candidate gets the check and `split` is a plain sort),
/// `sort` (by the playout score) or `borda` (by static rank + playout rank). `--gpu-wait-ms T` (60000, 1000 in
/// `dfpn-opening`): how long a node waits for its answer before keeping the static order; waiting makes the
/// benches reproducible.
fn gpu_order(d: &mut Dfpn, args: &[String]) {
    if let Some(r) = ranker(args) {
        let mode = gpu_order_mode(args);
        let mut h = RankHook::new(r, arg(args, "--gpu-order-plies", GPU_ORDER_PLIES), Duration::from_millis(gpu_wait_ms(args)), mode);
        h.split = d.o.hidden_cands;
        d.rank = Some(h);
    }
}

/// The ordering's totals over a benchmark, and the service's statistics.
fn rank_summary<'a>(hs: impl Iterator<Item = &'a HookStats>) -> Option<String> {
    let r = RANKER.get()?.as_ref()?;
    let mut t = HookStats::default();
    for h in hs {
        t.add(h);
    }
    Some(format!(
        "playout ordering: {} attacker nodes asked, {} unanswered, {} with a new move among the first width ({} moves entered), {:.1} s waited in all; {}",
        t.asked,
        t.unanswered,
        t.changed,
        t.entered,
        t.wait_us as f64 / 1e6,
        r.summary()
    ))
}

/// Wide-node bookkeeping counters of a benchmark, summed (`DfpnStats::wide_text`; docs/lab/widenode.md).
fn wide_summary<'a>(st: impl Iterator<Item = &'a DfpnStats>) -> String {
    let mut agg = DfpnStats::default();
    for s in st {
        agg.add_wide(s);
    }
    agg.wide_text()
}

/// Replay totals of a benchmark: tries and hits, steps by outcome, the failure memo, failures by cause.
fn replay_summary<'a>(st: impl Iterator<Item = &'a DfpnStats>) -> String {
    let (mut pp, mut tries, mut hits, mut nodes, mut mh, mut ms) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut steps, mut fail, mut gu, mut gs) = ([0u64; 4], [0u64; 5], 0u64, 0u64);
    let (mut vw, mut vct, mut zct, mut cf) = (0u64, 0u64, 0u64, 0u64);
    let mut agg = DfpnStats::default();
    for s in st {
        add_diag(&mut agg, s);
        vw += s.vcf_wins;
        vct += s.vcf_ct_wins;
        zct += s.zone_ct;
        cf += s.capture_forced;
        pp += s.pass_proven;
        gu += s.sim_giveups;
        gs += s.sim_skipped;
        tries += s.sim_tries;
        hits += s.sim_hits;
        nodes += s.sim_nodes;
        mh += s.memo_hits;
        ms += s.memo_stores;
        for k in 0..4 {
            steps[k] += s.sim_steps[k];
        }
        for k in 0..5 {
            fail[k] += s.sim_fail[k];
        }
    }
    let tss = if agg.tss_calls > 0 {
        format!(
            "\nthreat-space pre-check: {} searches, {} found a line ({} nodes, {:.1} thread-s); {} sub-search proofs of {} tried ({} MID calls, {:.1} thread-s); {} first moves put first",
            agg.tss_calls, agg.tss_found, agg.tss_nodes, agg.tss_us as f64 / 1e6, agg.tss_proven, agg.tss_tries, agg.tss_mids, agg.tss_sub_us as f64 / 1e6, agg.tss_first
        )
    } else {
        String::new()
    };
    format!(
        "pass proofs {pp}; replays {hits}/{tries}; replay steps {nodes} (proven {}, failed {}, budget {}, stopped {}); memo hits {mh}, stores {ms}; gave up {gu} times, {gs} replies left; failures {fail:?}\ncontinuous-four wins at attacker nodes {vw}, {vct} of them with capture threats; quiet nodes zoned by a capture-threat win {zct}; nodes forced by a capture win {cf}\n{}{tss}",
        steps[0], steps[1], steps[2], steps[3],
        diag_text(&agg)
    )
}

fn add_diag(a: &mut DfpnStats, s: &DfpnStats) {
    for k in 0..NCAUSE {
        a.sim_cause[k] += s.sim_cause[k];
    }
    for k in 0..16 {
        a.sim_cause_depth[k] += s.sim_cause_depth[k];
    }
    for k in 0..10 {
        a.uncov_dist[k] += s.uncov_dist[k];
    }
    for k in 0..3 {
        a.uncov_kind[k] += s.uncov_kind[k];
        a.uncov_listed[k] += s.uncov_listed[k];
    }
    a.transfer_tries += s.transfer_tries;
    a.transfer_hits += s.transfer_hits;
    for k in 0..4 {
        a.transfer_why[k] += s.transfer_why[k];
    }
    a.pass_transfers += s.pass_transfers;
    for k in 0..3 {
        a.transfer_site[k] += s.transfer_site[k];
    }
    a.transfer_multi += s.transfer_multi;
    for k in 0..2 {
        a.transfer_chained[k] += s.transfer_chained[k];
    }
    a.zone_walks += s.zone_walks;
    a.zone_found += s.zone_found;
    a.zone_memo += s.zone_memo;
    a.zone_steps += s.zone_steps;
    a.zone_cells += s.zone_cells;
    a.zone_uncovered += s.zone_uncovered;
    a.zone_missing += s.zone_missing;
    a.zone_capture += s.zone_capture;
    for k in 0..pente_core::dfpn::zone::NKIND {
        a.rzs_kind[k] += s.rzs_kind[k];
        a.rzs_nozone[k] += s.rzs_nozone[k];
    }
    for k in 0..pente_core::dfpn::zone::NMISS {
        a.rzs_miss[k] += s.rzs_miss[k];
        a.rzs_miss_kind[k] += s.rzs_miss_kind[k];
    }
    a.rzs_shared_hits += s.rzs_shared_hits;
    for k in 0..8 {
        a.rzs_survey[k] += s.rzs_survey[k];
    }
    for k in 0..3 {
        a.rzs_quiet[k] += s.rzs_quiet[k];
    }
    for k in 0..4 {
        a.rzs_open[k] += s.rzs_open[k];
        a.rzs_cov[k] += s.rzs_cov[k];
        a.rzs_zoned_open[k] += s.rzs_zoned_open[k];
    }
    for k in 0..2 {
        a.rzs_steps[k] += s.rzs_steps[k];
        a.rzs_rep[k] += s.rzs_rep[k];
    }
    a.rzs_walk_steps += s.rzs_walk_steps;
    a.rzs_layered += s.rzs_layered;
    a.tss_calls += s.tss_calls;
    a.tss_found += s.tss_found;
    a.tss_nodes += s.tss_nodes;
    a.tss_tries += s.tss_tries;
    a.tss_proven += s.tss_proven;
    a.tss_mids += s.tss_mids;
    a.tss_first += s.tss_first;
    a.tss_us += s.tss_us;
    a.tss_sub_us += s.tss_sub_us;
}

/// The RZS counters (`--rzs`, `--rzs-census`) as text; empty when none counted.
pub fn rzs_text(s: &DfpnStats) -> String {
    if s.rzs_kind.iter().sum::<u64>() == 0 {
        return String::new();
    }
    let kinds: Vec<String> = (0..pente_core::dfpn::zone::NKIND).filter(|&k| s.rzs_kind[k] > 0).map(|k| format!("{} {}", pente_core::dfpn::zone::RZS_KINDS[k], s.rzs_kind[k])).collect();
    let nz: Vec<String> = (0..pente_core::dfpn::zone::NKIND).filter(|&k| s.rzs_nozone[k] > 0).map(|k| format!("{} {}", pente_core::dfpn::zone::RZS_KINDS[k], s.rzs_nozone[k])).collect();
    format!(
        "\nrzs: pass proofs by kind: {}; quiet nodes zoned in walks {} (replies outside {}, inside {}); open replies at classified pass stages {:?} (dist 1-2/3-4/5-6/7+), at those with a zone {:?}, covered {:?}; replay steps on covered replies {} of {} at pass stages, covered replays proven {} of {}; census walk steps {}; transfers from zones with a quiet layer {}; transfer tries without a zone, by why: {}; missing entries met by cause {:?} (pass proofs {:?}); survey zones by layers 0/1/2/3+ without/with capture nodes {:?}",
        kinds.join(", "),
        s.rzs_quiet[0],
        s.rzs_quiet[1],
        s.rzs_quiet[2],
        s.rzs_open,
        s.rzs_zoned_open,
        s.rzs_cov,
        s.rzs_steps[0],
        s.rzs_steps[1],
        s.rzs_rep[0],
        s.rzs_rep[1],
        s.rzs_walk_steps,
        s.rzs_layered,
        nz.join(", "),
        s.rzs_miss,
        s.rzs_miss_kind,
        s.rzs_survey
    )
}

/// The replay-failure diagnostics of `DfpnStats` as text.
pub fn diag_text(s: &DfpnStats) -> String {
    let causes: Vec<String> = (0..NCAUSE).filter(|&k| s.sim_cause[k] > 0).map(|k| format!("{} {}", SIM_CAUSES[k], s.sim_cause[k])).collect();
    format!(
        "failed replays by root cause: {}; by template depth of the cause {:?}; uncovered replies: distance to the differing cells {:?}, real node forced/zone/full {:?}, in the template's list no/yes/unknown {:?}
transfers {}/{} (at pass stages / replay attacker nodes / replay defender nodes {:?}; with 2+ stones {}; from a transferred template {}/{}; failed: not extra defender stones only {}, stone in a shadow {}, no zone {}, zone in a shadow {}); proof zones: {} walks, {} found ({:.1} cells on average), {} memo reads, {} steps, {} zone nodes not covering their win, {} walks that met a proof not whole in the table, {} nodes with capture threats (no zone)",
        causes.join(", "),
        s.sim_cause_depth,
        s.uncov_dist,
        s.uncov_kind,
        s.uncov_listed,
        s.transfer_hits,
        s.transfer_tries,
        s.transfer_site,
        s.transfer_multi,
        s.transfer_chained[1],
        s.transfer_chained[0],
        s.transfer_why[0],
        s.transfer_why[1],
        s.transfer_why[2],
        s.transfer_why[3],
        s.zone_walks,
        s.zone_found,
        s.zone_cells as f64 / s.zone_found.max(1) as f64,
        s.zone_memo,
        s.zone_steps,
        s.zone_uncovered,
        s.zone_missing,
        s.zone_capture
    ) + &rzs_text(s)
}

fn table(args: &[String]) -> Table {
    let gb: f64 = arg(args, "--tt-gb", 2.0);
    let t0 = Instant::now();
    let want = (gb * (1u64 << 30) as f64) as usize;
    let t = new_table(want, args);
    let g = |b: usize| b as f64 / (1u64 << 30) as f64;
    eprintln!("table: {:.2} GB asked for (--tt-gb {gb}), {:.2} GB allocated ({:.2} s), replacement policy {} {:?}", g(want), g(t.bytes()), t0.elapsed().as_secs_f64(), t.policy(), t.params());
    if cfg!(feature = "tt16") || t.layout().1 {
        let (lay, large) = t.layout();
        eprintln!("table layout: {lay}{}", if large { ", on large pages" } else { "" });
    }
    if !cfg!(feature = "tt16") && t.bytes() != old_table_bytes(want) {
        eprintln!(
            "NOTE: before the table size fix (29 November) --tt-gb {gb} allocated {:.2} GB, not {:.2} GB: this run uses {:.2} GB more memory than an older binary did with the same command line",
            g(old_table_bytes(want)),
            g(t.bytes()),
            g(t.bytes() - old_table_bytes(want))
        );
    }
    t
}

/// What `Table::with_bytes(bytes)` allocated before the size fix: half the largest power of two buckets that fits
/// when `bytes` was an exact power of two buckets.
fn old_table_bytes(bytes: usize) -> usize {
    ((bytes / 96).next_power_of_two() / 2).max(1) * 96
}

/// `--load-proofs` settings: this run's rules, `--load-proofs-any-epoch` (load a file of another proof epoch,
/// or a format 2 file, which has none: only when its proofs are known to be still valid; the table then saves
/// epoch 0, so later resumes need the flag too) and `--proofs-assume-epoch N` (take the file as made by proof
/// epoch N: with the current epoch it loads, and later saves stay current; only for a file whose proofs the user
/// knows are still valid under this epoch) and `--load-proofs-uncertified` (load a file marked as holding proofs
/// of `--zone-transfer` or `--threat` runs; this run's files are then marked the same)
pub(crate) fn load_opts(args: &[String], tournament: bool) -> LoadOpts {
    let assume_epoch = args.iter().position(|a| a == "--proofs-assume-epoch").map(|i| {
        args.get(i + 1).and_then(|v| v.parse::<u32>().ok()).unwrap_or_else(|| {
            eprintln!("--proofs-assume-epoch takes a proof epoch (this prover's: {PROOF_EPOCH})");
            std::process::exit(2)
        })
    });
    LoadOpts {
        tournament: Some(tournament),
        any_epoch: args.iter().any(|a| a == "--load-proofs-any-epoch"),
        assume_epoch,
        uncertified: args.iter().any(|a| a == "--load-proofs-uncertified"),
        hints_only: false,
    }
}

fn saved_line(r: &ProofsSaved) -> String {
    format!(
        "{} of {} proofs, {:.1} MB, {}{}, mode {}",
        r.saved,
        r.eligible,
        r.bytes as f64 / (1u64 << 20) as f64,
        if r.complete { "complete (reloads replayable)" } else { "partial (reloads tagged LOADED: answers proven, not replayed)" },
        if r.uncertified != 0 { format!("; marked UNCERTIFIED ({}): loads only with --load-proofs-uncertified", uncertified_names(r.uncertified)) } else { String::new() },
        pente_core::hygiene::mode_line(r.mode)
    )
}

/// A table with the table options: `--tt-policy N` (replacement: 0 the old one, the default; 1 aged, experimental:
/// slower to prove under table pressure, see solving-strategies.md), `--tt-params` and
/// `--tt-stats` (count what every store does; atomic counters, costly when many threads share the table).
fn new_table(bytes: usize, args: &[String]) -> Table {
    let mut t = Table::with_bytes(bytes);
    let policy: u32 = arg(args, "--tt-policy", t.policy() as u32);
    if policy > POLICY_AGED as u32 {
        eprintln!("--tt-policy {policy}: the replacement policies are {POLICY_OLD} (old, the default) and {POLICY_AGED} (aged, experimental)");
        std::process::exit(2);
    }
    t.set_policy(policy as u8);
    // --tt-params "cheap proof work,proof bonus,disproof bonus,age cost,keep margin,refresh (0/1),cheap proof bonus"
    // (aged policy; a prefix sets the first ones)
    let ps: String = arg(args, "--tt-params", String::new());
    if !ps.is_empty() {
        let v: Vec<i64> = ps.split(',').map(|x| x.trim().parse().expect("--tt-params: numbers")).collect();
        let mut p = t.params();
        let g = |k: usize, d: i64| v.get(k).copied().unwrap_or(d);
        p.cheap_proof_work = g(0, p.cheap_proof_work as i64) as u32;
        p.proof_bonus = g(1, p.proof_bonus as i64) as i32;
        p.disproof_bonus = g(2, p.disproof_bonus as i64) as i32;
        p.age_cost = g(3, p.age_cost as i64) as i32;
        p.keep_margin = g(4, p.keep_margin as i64) as i32;
        p.refresh = g(5, p.refresh as i64) != 0;
        p.cheap_bonus = g(6, p.cheap_bonus as i64) as i32;
        t.set_params(p);
    }
    if args.iter().any(|a| a == "--tt-stats") {
        t.enable_counters();
    }
    t
}

/// The table's census (all of it) and, with `--tt-stats`, its store counters.
fn table_report(t: &Table) -> (Census, Option<TableCounts>) {
    (t.census_detail(usize::MAX), t.counts())
}

/// Sums of the per-position tables' reports, printed as two lines.
fn print_table_reports<'a>(rs: impl Iterator<Item = &'a (Census, Option<TableCounts>)>) {
    let (mut c, mut n, mut any) = (Census::default(), TableCounts::default(), false);
    for (ci, ni) in rs {
        c.add(ci);
        if let Some(ni) = ni {
            n.add(ni);
            any = true;
        }
    }
    println!("table at the end: {c}");
    if any {
        println!("table stores: {n}");
    }
}

/// `--tt-per-position`: the benches give each position a fresh table of its own, so a position's result does not
/// depend on what other threads stored meanwhile. Its size: `--tt-mb` (rounded down to a power of two buckets),
/// by default half of `--tt-gb` / threads rounded down so. Half, because that is what the benches always used:
/// before the size fix they printed the rounded size and allocated half of it (192 MB per position with the
/// default `--tt-gb 2` and 3 threads), so the standard benches stay comparable with older binaries. None: one
/// table shared by all positions (results then vary a little with thread timing).
fn per_position_bytes(args: &[String], threads: usize) -> Option<usize> {
    if !args.iter().any(|a| a == "--tt-per-position") {
        return None;
    }
    let gb: f64 = arg(args, "--tt-gb", 2.0);
    let share = (gb * (1u64 << 30) as f64 / threads.max(1) as f64) as usize;
    let mb: f64 = arg(args, "--tt-mb", 0.0);
    let b = if mb > 0.0 { Table::actual_bytes((mb * (1u64 << 20) as f64) as usize) } else { (Table::actual_bytes(share) / 2).max(96) };
    let t = new_table(96, args);
    eprintln!("table: a fresh {:.1} MB table per position, replacement policy {} {:?}", b as f64 / (1u64 << 20) as f64, t.policy(), t.params());
    Some(b)
}

/// The command line and the effective search options, logged once at the start of a run.
fn log_start(o: &ProveOpts) {
    eprintln!("command: {}", std::env::args().collect::<Vec<_>>().join(" "));
    eprintln!("options: {o:?}");
}

pub fn run(cmd: &str, args: &[String], threads: usize, tournament: bool) {
    if !matches!(cmd, "dfpn" | "dfpn-bench" | "dfpn-bench2") {
        GPU_WAIT_DEFAULT_MS.store(1000, Ordering::Relaxed);
    }
    // before any search thread exists
    let _ = ranker(args);
    match cmd {
        "dfpn" => {
            let a = args.to_vec();
            std::thread::Builder::new().stack_size(256 << 20).spawn(move || one(&a, tournament)).unwrap().join().unwrap()
        }
        "dfpn-bench" => bench(args, threads),
        "dfpn-bench2" => bench2(args, threads, tournament),
        _ => opening(args, threads, tournament),
    }
}

/// `dfpn --moves AND --replay-each [--replay-budget N] [--replay-each-limit K]`: the pass proof of `AND` (from the
/// table, `--load-proofs`) replayed by one searcher into each reply class of `AND`, far from the last move first, as
/// the tree's reply stage replays it (diagnostics; no give-up). One line per reply: proven, replay steps, the
/// failure cause and the table's evictions meanwhile.
fn replay_each(args: &[String], d: &mut Dfpn, pos: &Position) {
    let mut pt = pos.clone();
    pente_core::threat::flip_side(&mut pt);
    let proven = d.entry(&pt).is_some_and(|e| e.pn == 0);
    eprintln!("replay-each: template (pass) proven in the table: {proven}");
    // `--replay-each-cells "C1 C2"`: these replies instead of one representative per symmetry class (any member of a
    // class is as good as another by exact board symmetry; the representative is the lowest cell, often the worst
    // orientation for the template)
    let cells: String = arg(args, "--replay-each-cells", String::new());
    let named: Vec<u16> = cells.split(' ').filter_map(parse_cell).map(|c| c as u16).collect();
    let rs = if named.is_empty() { pente_core::ptree::sym_replies(pos) } else { named };
    let mut order: Vec<usize> = (0..rs.len()).collect();
    if pos.move_count > 0 {
        let last = pos.hist[pos.move_count - 1] as usize;
        order.sort_by_key(|&k| std::cmp::Reverse(cheb(rs[k] as usize, last)));
    }
    let budget: i64 = arg(args, "--replay-budget", 100_000i64);
    let lim: usize = arg(args, "--replay-each-limit", usize::MAX);
    // `--replay-repair N` (fix 5, docs/lab/e7-replay-diagnosis.md): holes in the template (an evicted or soft-dropped
    // entry, a move or reply with no counterpart) get a bounded df-pn search of the exact position, N MID calls
    // each, drawn from the replay budget
    let repair: u64 = arg(args, "--replay-repair", 0u64);
    // `--replay-each-clear mcache|vcf|both`: empty those caches before each replay; `--replay-each-debug CELL`: the
    // replay's failure details for that reply (`Dfpn::dbg`); `--replay-each-first "C1 C2"`: those replies first
    let clear: String = arg(args, "--replay-each-clear", String::new());
    let dbg_cell = parse_cell(&arg(args, "--replay-each-debug", String::new()));
    let first: String = arg(args, "--replay-each-first", String::new());
    let first: Vec<u16> = first.split(' ').filter_map(parse_cell).map(|c| c as u16).collect();
    order.sort_by_key(|&k| first.iter().position(|&c| c == rs[k]).unwrap_or(usize::MAX));
    let stones: Vec<usize> = (0..SIZE).filter(|&c| pos.board[c] == 1 || pos.board[c] == 2).collect();
    let (mut hits, mut tries) = (0, 0);
    let t0 = Instant::now();
    for &k in order.iter().take(lim) {
        let r = rs[k] as usize;
        let mut q = pos.clone();
        q.make(r);
        let (s0, f0, c0) = (d.stats.sim_nodes, d.stats.sim_fail, d.stats.sim_cause);
        let t1 = Instant::now();
        d.limit = u64::MAX;
        d.clear_caches(clear == "mcache" || clear == "both", clear == "vcf" || clear == "both");
        d.dbg = dbg_cell == Some(r);
        let r0 = d.set_repair(repair, true);
        let c1 = d.stats.mid_calls;
        let ok = d.replay(&mut q, &pt, budget);
        d.set_repair(r0.0, r0.1);
        d.dbg = false;
        tries += 1;
        hits += ok as usize;
        let df: Vec<u64> = (0..5).map(|i| d.stats.sim_fail[i] - f0[i]).collect();
        let dc: Vec<String> = (0..c0.len()).filter(|&i| d.stats.sim_cause[i] > c0[i]).map(|i| format!("{i}x{}", d.stats.sim_cause[i] - c0[i])).collect();
        let dn = stones.iter().map(|&s| cheb(s, r)).min().unwrap_or(99);
        eprintln!(
            "replay-each {tries} {} dist {dn}: {ok}, {} steps, {} MID calls, {:.2} s, fails {df:?}, causes [{}]; {hits}/{tries} so far, mcache {}",
            cell_name(r),
            d.stats.sim_nodes - s0,
            d.stats.mid_calls - c1,
            t1.elapsed().as_secs_f64(),
            dc.join(" "),
            d.mcache_len()
        );
    }
    eprintln!("replay-each: {hits}/{tries} proven in {:.1} s", t0.elapsed().as_secs_f64());
    if repair > 0 {
        eprintln!("{}", pente_core::dfpn::replay_fix_report());
    }
}

/// `dfpn --moves POS --twin-test "R1 R2 ..." --load-proofs --proofs FILE [--twin-budget B] [--twin-max K]
/// [--twin-orients K] [--twin-no-hint]`: each position POS + Ri (POS itself for an empty list) searched for proven
/// mirror and shift twins in the table and proved by replaying them (twin.rs), one searcher, one line per replay with
/// the steps, the time and the failure causes; then the process's twin counters.
fn twin_test(args: &[String], d: &mut Dfpn, tt: &Table, pos: &Position) {
    use pente_core::twin;
    let list: String = arg(args, "--twin-test", String::new());
    let rs: Vec<usize> = list.split(' ').filter_map(parse_cell).collect();
    let targets: Vec<Position> = if rs.is_empty() {
        vec![pos.clone()]
    } else {
        rs.iter().map(|&r| {
            let mut q = pos.clone();
            q.make(r);
            q
        }).collect()
    };
    let att = d.attacker();
    let budget = d.o.twin_budget;
    // `--twin-debug`: the replays' failure details (`Dfpn::dbg`)
    d.dbg = args.iter().any(|a| a == "--twin-debug");
    let line = |p: &Position| p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
    let mut proven = 0;
    for mut q in targets {
        let t0 = Instant::now();
        let already = d.entry(&q).is_some_and(|e| e.pn == 0);
        let twins = twin::find_twins(d, tt, &q, att, d.o.twin_max, d.o.twin_orients);
        eprintln!("twin-test [{}]: proven in the table already: {already}; {} twins ({:.2} s to find)", line(&q), twins.len(), t0.elapsed().as_secs_f64());
        let mut ok = false;
        for tw in &twins {
            let (s0, c0, f0) = (d.stats.sim_nodes, d.stats.sim_cause, d.stats.sim_fail);
            let t1 = Instant::now();
            d.limit = u64::MAX;
            ok = d.replay_mapped(&mut q, &tw.tpl, &tw.map, budget);
            let dc: Vec<String> = (0..c0.len()).filter(|&i| d.stats.sim_cause[i] > c0[i]).map(|i| format!("{} x{}", SIM_CAUSES[i], d.stats.sim_cause[i] - c0[i])).collect();
            let df: Vec<u64> = (0..5).map(|i| d.stats.sim_fail[i] - f0[i]).collect();
            eprintln!(
                "  from [{}] ({}, {} stones shared, template entry {:?}): {ok}, {} steps, {:.1} s; fails {df:?}; causes [{}]",
                line(&tw.tpl),
                tw.map.describe(),
                tw.overlap,
                d.entry(&tw.tpl).map(|e| (e.pn, e.width, e.work)),
                d.stats.sim_nodes - s0,
                t1.elapsed().as_secs_f64(),
                dc.join("; ")
            );
            eprintln!("  {}", twin::summary());
            if ok {
                break;
            }
        }
        proven += ok as usize;
        println!("twin-test [{}]: {}", line(&q), if ok { "proven by a twin" } else if twins.is_empty() { "no proven twin" } else { "not proven" });
    }
    println!("twin-test: {proven} proven");
    println!("{}", twin::summary());
    println!("{}", diag_text(&d.stats));
}

fn one(args: &[String], tournament: bool) {
    let s: String = arg(args, "--moves", "K10".to_string());
    let mv: Vec<usize> = s.split(' ').filter(|x| !x.is_empty()).map(|x| parse_cell(x).unwrap()).collect();
    let mut pos = Position::from_moves(&mv, tournament).unwrap();
    if args.iter().any(|a| a == "--pass") {
        pente_core::threat::flip_side(&mut pos);
    }
    let att: u8 = arg(args, "--attacker", pos.to_move);
    let tt = table(args);
    // --proofs PATH with --load-proofs (before the search) and --save-proofs (after it, every proof)
    let proofs_path: String = arg(args, "--proofs", String::new());
    if args.iter().any(|a| a == "--load-proofs") && !proofs_path.is_empty() {
        match tt.load_proofs_with(&proofs_path, load_opts(args, tournament)) {
            Ok(r) => eprintln!("loaded {proofs_path}: {r}"),
            Err(e) => {
                eprintln!("cannot load {proofs_path}: {e}");
                std::process::exit(2);
            }
        }
    }
    let t0 = Instant::now();
    let o = opts(args);
    log_start(&o);
    let mut d = Dfpn::new(&tt, att, o);
    d.limit = arg(args, "--nodes", 2_000_000u64);
    memo_flags(&mut d, args);
    // --stone-hint: as the tree's reply jobs, the last move (a defender stone) is the one the template lacks
    if d.o.stone_hint && pos.move_count > 0 && pos.to_move == att {
        let last = pos.hist[pos.move_count - 1] as usize;
        d.hint_stone = (pos.board[last] == 3 - att).then_some(last as u16);
    }
    // --replay-from "MOVES" [--replay-from-pass]: first try to prove the position by replaying the proof of that
    // position (after a pass with the flag) from the table
    let from: String = arg(args, "--replay-from", String::new());
    if args.iter().any(|a| a == "--replay-each") {
        // diagnostics: as the tree's reply stage, one searcher replays the proof of `--moves` after a pass into
        // every reply class there, far from the last move first; one line per reply (no give-up)
        replay_each(args, &mut d, &pos);
        return;
    }
    if args.iter().any(|a| a == "--twin-test") {
        // diagnostics: `--twin-test "R1 R2 ..."` proves `--moves` + each reply by replaying its proven twins from
        // the table (`--load-proofs`), one line per twin; `--twin-test ""`: `--moves` itself
        twin_test(args, &mut d, &tt, &pos);
        return;
    }
    let mut r = None;
    if !from.is_empty() {
        let fm: Vec<usize> = from.split(' ').filter(|x| !x.is_empty()).map(|x| parse_cell(x).unwrap()).collect();
        let mut pt = Position::from_moves(&fm, tournament).unwrap();
        let pass = args.iter().any(|a| a == "--replay-from-pass");
        if pass {
            pente_core::threat::flip_side(&mut pt);
        }
        let proven = d.entry(&pt).is_some_and(|e| e.pn == 0);
        let ok = proven && d.replay(&mut pos, &pt, arg(args, "--replay-budget", 1_000_000i64));
        eprintln!("replay of {from}{} (template proven in the table: {proven}): {ok}, {} steps, failures {:?}", if pass { ", pass" } else { "" }, d.stats.sim_nodes, d.stats.sim_fail);
        if ok {
            r = Some(true);
        }
    }
    let r = if r.is_some() { r } else { d.solve(&mut pos) };
    let line = d.main_line(&pos, 40);
    if let Some(i) = args.iter().position(|a| a == "--replay-debug") {
        // replay the proof of (position + attacker move + pass) into (position + attacker move + reply)
        let am = parse_cell(&args[i + 1]).unwrap();
        let rp = parse_cell(&args[i + 2]).unwrap();
        let mut pt = pos.clone();
        pt.make(am);
        pente_core::threat::flip_side(&mut pt);
        let mut pr = pos.clone();
        pr.make(am);
        pr.make(rp);
        eprintln!("template proven: {:?}", d.entry(&pt));
        d.dbg = true;
        d.limit = u64::MAX;
        let ok = d.replay(&mut pr, &pt, 100_000);
        eprintln!("replay into {}: {ok}; {:?}", cell_name(rp), d.stats.sim_fail);
    }
    if args.iter().any(|a| a == "--show") {
        for (m, pn, dn, k) in d.frontier(&pos, 30) {
            eprintln!("ply {}: {} pn {pn} dn {dn}", k + mv.len() + 1, if m == PASS_CELL { "pass".to_string() } else { cell_name(m) });
        }
    }
    println!(
        "{:?} for player {att} in {:.1} s: {:?}; line {}",
        r,
        t0.elapsed().as_secs_f64(),
        d.stats,
        line.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
    );
    let (c, n) = table_report(&tt);
    eprintln!("table at the end: {c}");
    if let Some(n) = n {
        eprintln!("table stores: {n}");
    }
    if args.iter().any(|a| a == "--save-proofs") && !proofs_path.is_empty() {
        let so = SaveOpts { min_work: arg(args, "--proofs-min-work", 0), tournament: Some(tournament), ..SaveOpts::default() };
        match tt.save_proofs_with(&proofs_path, so) {
            Ok(r) => eprintln!("saved {proofs_path}: {}", saved_line(&r)),
            Err(e) => eprintln!("cannot save {proofs_path}: {e}"),
        }
    }
    if let Some(s) = rank_summary(d.rank.as_ref().map(|h| &h.stats).into_iter()) {
        println!("{s}");
    }
    println!("root entry {:?}", d.entry(&pos));
    // the infinite-board mode this result rests on (hygiene: the run's options and the taint of the loaded files)
    println!("mode {}", pente_core::hygiene::mode_line(tt.save_mode()));
    println!("{}", replay_summary(std::iter::once(&d.stats)));
    println!("{}", d.stats.wide_text());
    if args.iter().any(|a| a == "--explain-disproof") {
        // why the attacker loses within its width: the defender's refutations, read back from the table
        let plies: usize = arg(args, "--explain-plies", 4);
        if r == Some(true) {
            println!("--explain-disproof: the position is proven, not disproven");
        } else {
            // an open search is explained as far as it goes: which attacker moves are refuted so far, and how
            let (lines, gaps) = d.explain_disproof(&pos, plies);
            let what = if r == Some(false) { "disproof" } else { "open search (partial refutation)" };
            println!("{what} for player {att} within width {}, {plies} plies deep{}:", d.o.attacker_width, if gaps > 0 { format!(" ({gaps} nodes not refuted in the table)") } else { String::new() });
            for l in lines {
                println!("{l}");
            }
        }
    }
}

fn bench(args: &[String], threads: usize) {
    let n: usize = arg(args, "--positions", 48);
    // --skip K leaves out the first K: with --tt-per-position a position's result does not depend on the others,
    // so a bench can be run in parts
    let ps: Vec<Position> = crate::cmds6::bench_positions(n).into_iter().skip(arg(args, "--skip", 0)).collect();
    let per_pos = per_position_bytes(args, threads);
    let shared = if per_pos.is_none() { Some(table(args)) } else { None };
    let o = opts(args);
    log_start(&o);
    let limit: u64 = arg(args, "--nodes", 200_000u64);
    let per: f64 = arg(args, "--seconds-per", 0.0);
    let verbose = args.iter().any(|a| a == "--verbose");
    let nomc = args.iter().any(|a| a == "--no-mcache");
    let t0 = Instant::now();
    let res = par_map(
        ps.len(),
        threads,
        |i| {
            let own: Table;
            let tt: &Table = match &shared {
                Some(t) => t,
                None => {
                    own = new_table(per_pos.unwrap(), args);
                    &own
                }
            };
            let mut p = ps[i].clone();
            let mut d = Dfpn::new(tt, p.to_move, o.clone());
            d.use_mcache = !nomc;
            d.limit = limit;
            memo_flags(&mut d, args);
            if per > 0.0 {
                d.deadline = Some(Instant::now() + std::time::Duration::from_secs_f64(per));
            }
            let ts = Instant::now();
            let r = d.solve(&mut p);
            if verbose {
                let mv = ps[i].moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
                eprintln!("position {i} ({mv}): {:?} in {:.1} s, {:?}", r, ts.elapsed().as_secs_f64(), d.stats);
            }
            // the result, the search's counters, its own table's report (--tt-per-position), the playout ordering's
            // counters
            let rep = if shared.is_none() { Some(table_report(tt)) } else { None };
            (r, d.stats.clone(), rep, d.rank.as_ref().map(|h| h.stats.clone()).unwrap_or_default())
        },
        |_| {},
    );
    let proven = res.iter().filter(|x| x.0 == Some(true)).count();
    let dis = res.iter().filter(|x| x.0 == Some(false)).count();
    let calls: u64 = res.iter().map(|x| x.1.mid_calls).sum();
    let sh: u64 = res.iter().map(|x| x.1.sim_hits).sum();
    let st: u64 = res.iter().map(|x| x.1.sim_tries).sum();
    println!("{} positions: {proven} proven, {dis} disproven (within width); {calls} MID calls; simulation {sh}/{st}; {:.1} s wall", ps.len(), t0.elapsed().as_secs_f64());
    let flags: String = res.iter().map(|x| match x.0 { Some(true) => '1', Some(false) => '0', None => '.' }).collect();
    println!("results {flags}");
    // per position, to compare the cost of the proofs two runs share
    println!("MID calls by position {}", res.iter().map(|x| x.1.mid_calls.to_string()).collect::<Vec<_>>().join(","));
    println!("{}", replay_summary(res.iter().map(|x| &x.1)));
    println!("{}", wide_summary(res.iter().map(|x| &x.1)));
    match &shared {
        Some(t) => print_table_reports(std::iter::once(&table_report(t))),
        None => print_table_reports(res.iter().filter_map(|x| x.2.as_ref())),
    }
    if let Some(s) = rank_summary(res.iter().map(|x| &x.3)) {
        println!("{s}");
    }
}

#[derive(Clone)]
struct Row {
    reply: usize,
    result: Option<bool>,
    calls: u64,
    seconds: f64,
    /// settings of the search copy that decided the reply
    width: usize,
    pass_cost: u32,
    widen: usize,
    line: String,
    pass_proven: u64,
    sim_hits: u64,
    full_width: u64,
}

/// The long run: every class of Player 2's reply, Player 1 attacking, in rounds of doubling budgets over one
/// shared table, until every reply is proven or the time is up. After each round the results go to
/// `--out` (the Research tab reads them) and every proof in the table to `--proofs` (reloaded on restart).
fn opening(args: &[String], threads: usize, tournament: bool) {
    let label = if tournament { "tournament" } else { "free" };
    // the root: after K10 by default, or any position (--root "K10 ..."), the defender to move; Player 1 attacks
    let root_moves_s: String = arg(args, "--root", "K10".to_string());
    let root_mv: Vec<usize> = root_moves_s.split(' ').filter_map(parse_cell).collect();
    let p0 = Position::from_moves(&root_mv, tournament).unwrap();
    // the side that attacks in every search of this run (the replies are the other side's moves)
    let attacker = 3 - p0.to_move;
    log_start(&opts(args));
    let custom_root = root_mv != vec![CENTER];
    let mut s0 = pente_core::search::Searcher::new(10);
    let mut replies: Vec<usize> = s0.root_moves(&p0, true).into_iter().map(|x| x.0).collect();
    if custom_root {
        // the defender's moves that matter, by the prover's own (sound) rule
        let probe = Table::with_bytes(1 << 24);
        let mut d = Dfpn::new(&probe, 3 - p0.to_move, opts(args));
        let mut q = p0.clone();
        replies = d.root_replies(&mut q).into_iter().map(|m| m as usize).collect();
        eprintln!("root {}: {} defender replies", root_moves_s, replies.len());
    }
    replies.sort_by_key(|&r| std::cmp::Reverse(cheb(r, CENTER)));
    if let Some(only) = args.iter().position(|a| a == "--replies").and_then(|i| args.get(i + 1)) {
        let keep: Vec<usize> = only.split(',').filter_map(parse_cell).collect();
        replies.retain(|r| keep.contains(r));
    }
    let tt = table(args);
    let proofs_path: String = arg(args, "--proofs", format!("../data/trees/proofs-{label}.bin"));
    // the proofs are saved after each round, by default the searched ones (work 3 or more, as before): a partial
    // file, whose proofs reload tagged LOADED (they answer "proven" but are not replayed as templates).
    // --proofs-min-work 0 saves every proof, cheap ones too: a complete file, whose proofs reload replayable, but
    // about 15 bytes per proof in the table (89M proofs in the H12 run: 1.3 GB, plus as much again for the
    // temporary file while it is written). At most --proofs-max-mb is written (the least work left out first,
    // which makes the file partial).
    let proofs_min_work: u32 = arg(args, "--proofs-min-work", 3);
    let proofs_max: usize = (arg(args, "--proofs-max-mb", 4096.0f64) * (1u64 << 20) as f64 / 15.0) as usize;
    // off unless asked for, and only files of this prover's proof epoch (--load-proofs-any-epoch for others, and
    // for format 2 files, which have none): a run after a soundness fix must not reload proofs made before it
    if args.iter().any(|a| a == "--load-proofs") {
        match tt.load_proofs_with(&proofs_path, load_opts(args, tournament)) {
            Ok(r) => eprintln!("loaded {proofs_path}: {r}"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => eprintln!("no proofs file {proofs_path} yet"),
            Err(e) => {
                // an old-format file does not say which side its proofs are for; the caller has to
                let legacy: u8 = arg(args, "--legacy-attacker", 0);
                let old_format = e.to_string().contains("old-format");
                if !old_format || (legacy != 1 && legacy != 2) || !load_opts(args, tournament).any_epoch {
                    let hint = if old_format {
                        " Its keys do not record the attacker. If every proof in it was searched with Player N attacking (Player 1 for runs from an odd number of root stones, like every run before the format change), and its proofs are still valid (old-format files predate the capture-flank zone fix), add --legacy-attacker N --load-proofs-any-epoch."
                    } else {
                        ""
                    };
                    eprintln!("cannot load {proofs_path}: {e}.{hint} Not starting, so the file is not overwritten.");
                    std::process::exit(2);
                }
                match tt.load_proofs_legacy(&proofs_path, legacy) {
                    Ok(n) => {
                        eprintln!("WARNING: {proofs_path} is an old-format proofs file: loaded {n} proven positions as Player {legacy} attacking (--legacy-attacker). It is rewritten in the new format after the first round.");
                        if legacy != attacker {
                            eprintln!("WARNING: this run's attacker is Player {attacker}: the loaded proofs will not be used");
                        }
                    }
                    Err(e2) => {
                        eprintln!("cannot load {proofs_path}: {e2}");
                        std::process::exit(2);
                    }
                }
            }
        }
    }
    let base = opts(args);
    // round configurations "width:pass_cost", cycled; the budget doubles after each full cycle
    // "width:pass_cost[:widen_step]"
    let configs: Vec<(usize, u32, usize)> = arg(args, "--configs", "10:150:5,12:150:4,6:400,5:250".to_string())
        .split(',')
        .filter_map(|x| {
            let mut it = x.split(':');
            Some((it.next()?.parse().ok()?, it.next().and_then(|c| c.parse().ok()).unwrap_or(150), it.next().and_then(|c| c.parse().ok()).unwrap_or(0)))
        })
        .collect();
    let widths: Vec<usize> = configs.iter().map(|c| c.0).collect();
    let mut budget: u64 = arg(args, "--start", 400_000u64);
    let seconds: f64 = arg(args, "--seconds", 3600.0);
    let out: String = arg(args, "--out", format!("../data/proofs-{label}-dfpn.js"));
    let gpu = args.iter().any(|a| a == "--gpu");
    let root_pass = !args.iter().any(|a| a == "--no-root-pass");
    let tpl_jobs: usize = arg(args, "--template-jobs", 4);
    let tpl_focus = args.iter().any(|a| a == "--template-focus");
    // diversified copies (searches are deterministic: equal settings would duplicate work), "width:pass_cost:widen,..."
    let var_s: String = arg(args, "--variants", "10:150:5,4:150:0,12:150:4,6:400:0,14:300:7,5:250:0,8:150:4,8:400:0,10:400:5,4:400:0,12:300:4,6:150:0,16:150:4,5:150:0,9:250:3,7:250:0".to_string());
    let var_v: Vec<(usize, u32, usize)> = var_s
        .split(',')
        .filter_map(|x| {
            let mut it = x.split(':');
            Some((it.next()?.parse().ok()?, it.next().and_then(|c| c.parse().ok()).unwrap_or(150), it.next().and_then(|c| c.parse().ok()).unwrap_or(0)))
        })
        .collect();
    let var_tab: &[(usize, u32, usize)] = &var_v;
    eprintln!(
        "root {root_moves_s} ({label} rule), Player {attacker} attacks; round configs (width:pass cost:widen) {:?}, copy variants {:?}; start budget {budget} MID calls, {seconds:.0} s, {threads} threads, template copies {tpl_jobs}{}, root pass {root_pass}, proofs file {proofs_path}",
        configs,
        var_v,
        if tpl_focus { " (focus)" } else { "" }
    );
    let mut tpl = p0.clone();
    pente_core::threat::flip_side(&mut tpl);
    assert_eq!(tpl.to_move, attacker);
    let root_label = format!("{root_moves_s}, pass");
    let root_orders = if gpu { crate::cmds6::gpu_root_order(&replies, tournament, arg(args, "--gpu-per", 2048), 16) } else { None };
    let t0 = Instant::now();
    let stop = AtomicBool::new(false);
    let mut rows: Vec<Row> = replies.iter().map(|&r| Row { reply: r, result: None, calls: 0, seconds: 0.0, width: 0, pass_cost: 0, widen: 0, line: String::new(), pass_proven: 0, sim_hits: 0, full_width: 0 }).collect();
    eprintln!("{} replies, {label} rule, widths {:?}, table {:.1} GB, {:.0} s", replies.len(), widths, tt.bytes() as f64 / (1u64 << 30) as f64, seconds);
    std::thread::scope(|sc| {
        sc.spawn(|| {
            while t0.elapsed().as_secs_f64() < seconds {
                std::thread::sleep(std::time::Duration::from_millis(500));
                if rows_done(&stop) {
                    return;
                }
            }
            stop.store(true, Ordering::Relaxed);
        });
        let mut round = 0usize;
        loop {
            let mut todo: Vec<usize> = (0..rows.len()).filter(|&i| rows[i].result != Some(true)).collect();
            // the pass template first: "K10, Player 2 passes" (Player 1 to move again); once proven, every
            // reply first tries to replay it (a far reply is nearly a pass)
            let tpl_proven = tt.get(table_key(&tpl, attacker)).is_some_and(|e| e.pn == 0);
            if root_pass && !tpl_proven {
                // several copies with different widths: they share the table, so each one's proofs help the others.
                // With --template-focus every other round gives all threads to the template alone
                let focus = tpl_focus && round % 2 == 0;
                if focus {
                    todo.clear();
                }
                for v in 0..(if focus { threads.max(tpl_jobs) } else { tpl_jobs }) {
                    todo.insert(0, usize::MAX - v);
                }
            }
            if todo.is_empty() || stop.load(Ordering::Relaxed) {
                break;
            }
            // few replies left: spare threads run diversified copies of them (variant in the high bits)
            let n_rep = todo.iter().filter(|&&j| j < usize::MAX - 16).count();
            if n_rep > 0 && todo.len() < threads {
                let reps: Vec<usize> = todo.iter().copied().filter(|&j| j < usize::MAX - 16).collect();
                let mut v = 1;
                while todo.len() < threads {
                    for &j in &reps {
                        if todo.len() < threads {
                            todo.push(j | (v << 32));
                        }
                    }
                    v += 1;
                }
            }
            let (w, pcost, widen) = configs[round % configs.len()];
            let proven_now: Vec<usize> = rows.iter().filter(|r| r.result == Some(true)).map(|r| r.reply).collect();
            let tr = Instant::now();
            let res = par_map(
                todo.len(),
                threads,
                |k| {
                    let i = todo[k];
                    if i >= usize::MAX - 16 {
                        let v = usize::MAX - i;
                        let mut pos = tpl.clone();
                        let mut o = base.clone();
                        // 16 distinct variants (searches are deterministic: equal settings would duplicate work):
                        // (width, pass cost, widening step)
                        let (vw, vp, vs) = if v == 0 { (w, pcost, widen) } else { var_tab[v % var_tab.len()] };
                        o.attacker_width = vw;
                        o.pass_cost = vp;
                        o.widen_step = vs;
                        if vs > 0 {
                            o.hidden_cands = 8;
                        }
                        let hc = o.hidden_cands;
                        let mut d = Dfpn::new(&tt, pos.to_move, o);
                        d.limit = budget * 2;
                        d.stop = Some(&stop);
                        memo_flags(&mut d, args);
                        let ts = Instant::now();
                        let r = d.solve(&mut pos);
                        eprintln!(
                            "round {round} copy {v} (width {vw}, pass cost {vp}, widen {vs}, hidden cands {hc}): pass template ({root_label}): {:?} in {:.0} s, {} MID calls, pass proofs {}, replays {}/{} (failures {:?}, steps by outcome {:?}, memo hits {})",
                            r,
                            ts.elapsed().as_secs_f64(),
                            d.stats.mid_calls,
                            d.stats.pass_proven,
                            d.stats.sim_hits,
                            d.stats.sim_tries,
                            d.stats.sim_fail,
                            d.stats.sim_steps,
                            d.stats.memo_hits
                        );
                        return (r, d.stats.clone(), ts.elapsed().as_secs_f64(), String::new(), (vw, vp, vs));
                    }
                    let (i, var) = (i & 0xffff_ffff, i >> 32);
                    let mut pos = p0.clone();
                    pos.make(rows[i].reply);
                    let mut o = base.clone();
                    o.attacker_width = w;
                    o.pass_cost = pcost;
                    o.widen_step = widen;
                    if var > 0 {
                        let (a, b, c) = var_tab[var % var_tab.len()];
                        o.attacker_width = a;
                        o.pass_cost = b;
                        o.widen_step = c;
                    }
                    if o.widen_step > 0 {
                        o.hidden_cands = 8;
                    }
                    if let Some(ro) = &root_orders {
                        o.root_moves = ro[i].clone();
                    }
                    let cfg = (o.attacker_width, o.pass_cost, o.widen_step);
                    let hc = o.hidden_cands;
                    let mut d = Dfpn::new(&tt, pos.to_move, o);
                    d.limit = budget;
                    d.stop = Some(&stop);
                    memo_flags(&mut d, args);
                    let ts = Instant::now();
                    let tpl_ok = d.entry(&tpl).is_some_and(|e| e.pn == 0);
                    let mut r = if tpl_ok && d.replay(&mut pos, &tpl, 2_000_000) { Some(true) } else { None };
                    // a proven sibling reply's proof, replayed here (nearest replies first)
                    if r.is_none() {
                        let mut sibs: Vec<usize> = proven_now.clone();
                        sibs.sort_by_key(|&s| cheb(s, rows[i].reply));
                        for &s in sibs.iter().take(6) {
                            let mut sp = p0.clone();
                            sp.make(s);
                            if d.entry(&sp).is_some_and(|e| e.pn == 0) && d.replay(&mut pos, &sp, 1_000_000) {
                                r = Some(true);
                                break;
                            }
                        }
                    }
                    let r = if r.is_some() { r } else { d.solve(&mut pos) };
                    let line = if r == Some(true) { d.main_line(&pos, 40).iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ") } else { String::new() };
                    eprintln!(
                        "round {round} copy {var} (width {}, pass cost {}, widen {}, hidden cands {hc}): {} (distance {}): {:?} in {:.0} s, {} MID calls, pass proofs {}, replays {}/{} (failures {:?}, steps by outcome {:?}, memo hits {})",
                        cfg.0,
                        cfg.1,
                        cfg.2,
                        cell_name(rows[i].reply),
                        cheb(rows[i].reply, CENTER),
                        r,
                        ts.elapsed().as_secs_f64(),
                        d.stats.mid_calls,
                        d.stats.pass_proven,
                        d.stats.sim_hits,
                        d.stats.sim_tries,
                        d.stats.sim_fail,
                        d.stats.sim_steps,
                        d.stats.memo_hits
                    );
                    (r, d.stats.clone(), ts.elapsed().as_secs_f64(), line, cfg)
                },
                |_| {},
            );
            for (k, (r, st, secs, line, cfg)) in res.into_iter().enumerate() {
                if todo[k] >= usize::MAX - 16 {
                    continue;
                }
                let row = &mut rows[todo[k] & 0xffff_ffff];
                row.calls += st.mid_calls;
                row.seconds += secs;
                row.pass_proven += st.pass_proven;
                row.sim_hits += st.sim_hits;
                row.full_width += st.full_width;
                // the settings of the copy that decided the reply (not the round's configuration)
                if r == Some(true) {
                    row.result = Some(true);
                    (row.width, row.pass_cost, row.widen) = cfg;
                    row.line = line;
                } else if row.result.is_none() && r == Some(false) {
                    row.result = Some(false);
                    (row.width, row.pass_cost, row.widen) = cfg;
                }
            }
            let proven = rows.iter().filter(|r| r.result == Some(true)).count();
            let cs = tt.census_detail(1 << 16);
            let ts = Instant::now();
            let so = SaveOpts { min_work: proofs_min_work, max: proofs_max, tournament: Some(tournament) };
            let saved = match tt.save_proofs_with(&proofs_path, so) {
                Ok(r) => saved_line(&r),
                Err(e) => {
                    eprintln!("cannot save {proofs_path}: {e}");
                    "none".to_string()
                }
            };
            eprintln!(
                "== round {round} (config width {w}, pass cost {pcost}, widen {widen}; {budget} MID calls per reply) done in {:.0} s; {proven}/{} proven; table sample: {cs}; proofs saved: {saved}, in {:.1} s; {:.0} s total",
                tr.elapsed().as_secs_f64(),
                rows.len(),
                ts.elapsed().as_secs_f64(),
                t0.elapsed().as_secs_f64()
            );
            if let Some(n) = tt.counts() {
                eprintln!("table stores: {n}");
            }
            if let Some(r) = RANKER.get().and_then(|r| r.as_ref()) {
                eprintln!("playout ordering: {}", r.summary());
            }
            write_results(&out, label, &rows, round, budget, &widths, t0.elapsed().as_secs_f64(), gpu, tt.bytes(), tt.save_mode());
            round += 1;
            if round % configs.len() == 0 {
                budget = budget.saturating_mul(2);
            }
        }
        stop.store(true, Ordering::Relaxed);
    });
    let proven = rows.iter().filter(|r| r.result == Some(true)).count();
    eprintln!("{proven}/{} replies proven won for Player 1 ({label} rule) in {:.0} s; wrote {out}", rows.len(), t0.elapsed().as_secs_f64());
}

fn rows_done(stop: &AtomicBool) -> bool {
    stop.load(Ordering::Relaxed)
}

#[allow(clippy::too_many_arguments)]
fn write_results(out: &str, label: &str, rows: &[Row], round: usize, budget: u64, widths: &[usize], secs: f64, gpu: bool, bytes: usize, mode: u16) {
    let rs: Vec<String> = rows
        .iter()
        .map(|r| {
            format!(
                "{{\"move\":\"{}\",\"dist\":{},\"result\":\"{}\",\"midCalls\":{},\"seconds\":{:.0},\"width\":{},\"passCost\":{},\"widen\":{},\"passProven\":{},\"replays\":{},\"fullWidth\":{},\"line\":\"{}\"}}",
                cell_name(r.reply),
                cheb(r.reply, CENTER),
                match r.result { Some(true) => "P1 wins", Some(false) => "not within the restricted moves", None => "open" },
                r.calls,
                r.seconds,
                r.width,
                r.pass_cost,
                r.widen,
                r.pass_proven,
                r.sim_hits,
                r.full_width,
                r.line
            )
        })
        .collect();
    let proven = rows.iter().filter(|r| r.result == Some(true)).count();
    let json = format!(
        "{{\"date\":\"{}\",\"rule\":\"{label}\",\"method\":\"df-pn\",\"mode\":\"{}\",\"rounds\":{},\"lastBudget\":{budget},\"widths\":\"{}\",\"gpuRoot\":{gpu},\"tableGB\":{:.1},\"proven\":{proven},\"replies\":{},\"seconds\":{secs:.0},\"rows\":[{}]}}",
        crate::cmds2::today(),
        pente_core::hygiene::mode_line(mode),
        round + 1,
        widths.iter().map(|w| w.to_string()).collect::<Vec<_>>().join(","),
        bytes as f64 / (1u64 << 30) as f64,
        rows.len(),
        rs.join(",")
    );
    let var = format!("PENTE_DFPN_{}", label.to_uppercase());
    let tmp = format!("{out}.tmp");
    if std::fs::write(&tmp, format!("window.{var} = {json};\n")).is_ok() {
        let _ = std::fs::rename(&tmp, out);
    }
}

/// Quiet opening positions: Player 1 starts at K10, Player 2 replies within 3 points, then the engine plays both
/// sides (short searches with some noise) for 6 to 12 more stones. A position is kept when a deeper search
/// gives the side to move a clear advantage and it has no continuous-four win. Cached per rule:
/// `../data/bench2.txt` holds the free-rule set (the one in the write-up), `../data/bench2-tournament.txt` the
/// tournament one. A cache with positions that are illegal under the rule is refused, never overwritten (the old
/// code silently regenerated and overwrote the free-rule set when run without `--free`), and generation keeps
/// positions in game order, so the same set comes out whatever the thread timing.
fn bench2_positions(n: usize, tournament: bool, threads: usize) -> Vec<Position> {
    let (path, rule) = if tournament { ("../data/bench2-tournament.txt", "tournament") } else { ("../data/bench2.txt", "free") };
    let mut had = 0;
    if let Ok(s) = std::fs::read_to_string(path) {
        let lines: Vec<&str> = s.lines().filter(|l| !l.trim().is_empty()).collect();
        let v: Vec<Position> = lines
            .iter()
            .filter_map(|l| {
                let mv: Vec<usize> = l.split(' ').filter_map(parse_cell).collect();
                Position::from_moves(&mv, tournament).ok()
            })
            .collect();
        if v.len() < lines.len() {
            eprintln!("{path}: {} of its {} positions are not legal under the {rule} rule; not using it (and not overwriting it)", lines.len() - v.len(), lines.len());
            std::process::exit(2);
        }
        if v.len() >= n {
            eprintln!("quiet positions: {rule} rule, from {path}");
            return v.into_iter().take(n).collect();
        }
        had = v.len();
    }
    eprintln!("quiet positions: generating {n} ({rule} rule) into {path}, which had {had}");
    use pente_core::play::Rng;
    let found = std::sync::atomic::AtomicUsize::new(0);
    let res = par_map(
        n * 6,
        threads,
        |g| -> Option<Vec<usize>> {
            // games are handed out in order, so once n are found every earlier game has run: the first n by game
            // number do not depend on the timing
            if found.load(Ordering::Relaxed) >= n {
                return None;
            }
            let mut rng = Rng(1000 + g as u64 * 7919);
            let mut s = pente_core::search::Searcher::new(16);
            let mut p = Position::new(tournament);
            p.make(CENTER);
            let near: Vec<usize> = tables().onboard.iter().map(|&c| c as usize).filter(|&c| c != CENTER && cheb(c, CENTER) <= 3).collect();
            p.make(near[rng.below(near.len())]);
            let target = 8 + (g % 7);
            while p.move_count < target && p.winner == 0 {
                // the best of a few short searches' candidates, with noise
                let ms = s.root_moves(&p, false);
                let k = ms.len().min(3);
                let m = ms[rng.below(k.max(1))].0;
                p.make(m);
            }
            if p.winner != 0 || p.n4(3 - p.to_move) > 0 {
                return None;
            }
            let mut q = p.clone();
            // the set's filter as it was generated (fours only), whatever the solver's default
            if pente_core::threat::Vcf::new(20_000).with_capture_threats(false).solve(&mut q, 10).is_some() {
                return None;
            }
            let (v, _) = s.probe(&mut q, 8, 400_000, 12);
            if v >= 250 {
                found.fetch_add(1, Ordering::Relaxed);
                return Some(p.moves());
            }
            None
        },
        |_| {},
    );
    let v: Vec<Vec<usize>> = res.into_iter().flatten().take(n).collect();
    let text: Vec<String> = v.iter().map(|m| m.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")).collect();
    let _ = std::fs::write(path, text.join("\n") + "\n");
    v.iter().map(|m| Position::from_moves(m, tournament).unwrap()).collect()
}

fn bench2(args: &[String], threads: usize, tournament: bool) {
    let n: usize = arg(args, "--positions", 32);
    let mut ps = bench2_positions(n, tournament, threads);
    // --only i,j,..: just these positions of the set (0-based), in that order
    if let Some(only) = args.iter().position(|a| a == "--only").and_then(|i| args.get(i + 1)) {
        let keep: Vec<usize> = only.split(',').filter_map(|x| x.trim().parse().ok()).collect();
        ps = keep.iter().filter_map(|&i| ps.get(i).cloned()).collect();
    }
    // --skip K leaves out the first K (of the --only list when both are given): with --tt-per-position a
    // position's result does not depend on the others, so a bench can be run in parts
    let ps: Vec<Position> = ps.into_iter().skip(arg(args, "--skip", 0)).collect();
    eprintln!("{} quiet opening positions", ps.len());
    let per_pos = per_position_bytes(args, threads);
    let shared = if per_pos.is_none() { Some(table(args)) } else { None };
    let o = opts(args);
    log_start(&o);
    let limit: u64 = arg(args, "--nodes", 300_000u64);
    let verbose = args.iter().any(|a| a == "--verbose");
    let t0 = Instant::now();
    let res = par_map(ps.len(), threads, |i| {
        let own: Table;
        let tt: &Table = match &shared {
            Some(t) => t,
            None => {
                own = new_table(per_pos.unwrap(), args);
                &own
            }
        };
        let mut p = ps[i].clone();
        let mut d = Dfpn::new(tt, p.to_move, o.clone());
        d.limit = limit;
        memo_flags(&mut d, args);
        let ts = Instant::now();
        let r = d.solve(&mut p);
        let secs = ts.elapsed().as_secs_f64();
        if verbose {
            let s = &d.stats;
            eprintln!("position {i}: {r:?}, {} MID calls ({} replay steps), {secs:.1} s; terminal tests {:.1} s, attacker lists {:.1} s, defender lists {:.1} s, children {:.1} s", s.mid_calls, s.sim_nodes, s.ms[0] as f64 / 1e6, s.ms[1] as f64 / 1e6, s.ms[2] as f64 / 1e6, s.ms[3] as f64 / 1e6);
        }
        // as in `bench`, and the search's seconds
        let rep = if shared.is_none() { Some(table_report(tt)) } else { None };
        (r, d.stats.clone(), rep, d.rank.as_ref().map(|h| h.stats.clone()).unwrap_or_default(), secs)
    }, |_| {});
    let proven = res.iter().filter(|x| x.0 == Some(true)).count();
    let calls: u64 = res.iter().map(|x| x.1.mid_calls).sum();
    println!("{} quiet positions: {proven} proven; {calls} MID calls; {:.1} s wall", ps.len(), t0.elapsed().as_secs_f64());
    let flags: String = res.iter().map(|x| match x.0 { Some(true) => '1', Some(false) => '0', None => '.' }).collect();
    println!("results {flags}");
    // per position, to compare the cost of the proofs two runs share
    println!("MID calls by position {}", res.iter().map(|x| x.1.mid_calls.to_string()).collect::<Vec<_>>().join(","));
    println!("{}", replay_summary(res.iter().map(|x| &x.1)));
    println!("{}", wide_summary(res.iter().map(|x| &x.1)));
    match &shared {
        Some(t) => print_table_reports(std::iter::once(&table_report(t))),
        None => print_table_reports(res.iter().filter_map(|x| x.2.as_ref())),
    }
    // where the searching threads' time went (seconds, summed over positions; the machine's load scales all of it)
    let ms = |k: usize| res.iter().map(|x| x.1.ms[k]).sum::<u64>() as f64 / 1e6;
    println!(
        "time: {:.1} thread-s in searches; terminal tests {:.1}, attacker lists {:.1}, defender lists {:.1}, children {:.1}",
        res.iter().map(|x| x.4).sum::<f64>(),
        ms(0),
        ms(1),
        ms(2),
        ms(3)
    );
    if let Some(s) = rank_summary(res.iter().map(|x| &x.3)) {
        println!("{s}");
    }
}
