//! Options of the proof tree's AND expansion (src/ptree.rs: `reply_stage` and `execute`'s AND arm; strategy item 3,
//! docs/strategy-2026-11-30.md).
//!
//! * `--reply-jobs N`: after the reply stage's table lookups and pass-proof replays, every reply still open gets a
//!   small df-pn job of its own (N MID calls, far from the last move first), as `dfpn-opening`'s round 0 does; a
//!   reply the job proves counts as proven at expansion. 0 (the default) is off: the stage is as before.
//! * `--reply-jobs-total N`: no further mini-job at one AND node once its mini-jobs have used N MID calls
//!   (default 2000000).
//! * `--reply-giveup "T,R"`: the mini-jobs stop after T tries with fewer than one in R proven (default 16,4).
//! * `--reply-jobs-final M`: at a wide AND node, where the mini-jobs tried every open reply (no give-up, total not
//!   reached), proved at least `--reply-jobs-few K` of them (default 8) and left at most K open, each reply left
//!   gets one more job of M MID calls (as `dfpn-opening`'s round 0 gives a near reply up to 400k calls), still
//!   within `--reply-jobs-total`. A node with few replies open from the start gets none: its explicit replies get
//!   the tree's own jobs. 0 (the default) is off. Only with `--reply-jobs`.
//! * `--table-first K`: an AND leaf whose pass position is not proven, with at most K replies not proven in the
//!   table, skips its pass child and goes to the reply stage at once. 0 (the default) is off.
//!
//! The options are read once from the command line (`std::env::args`), so `dfpn-tree` takes them without a change
//! to its own option parsing. Like the tree's other flags they are not saved with the tree: repeat them on every
//! resume. Tests set them with `set_for_test` (process-wide, so tests that change them must not run side by side).
//!
//! Soundness: a reply counts as proven only by a df-pn proof of its own position, made by the worker's `Dfpn` in
//! the tree's certified job modes (the rule of a leaf job); the reply accounting (proven at expansion + explicit
//! = replies) is unchanged. Table-first only skips an optional pass child: every reply is still looked up, proven
//! by a job, or made an explicit child.
use std::sync::{OnceLock, RwLock};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AndxOpts {
    /// MID calls of the mini-job of each reply left open by the replays (0: no mini-jobs)
    pub reply_jobs: u64,
    /// MID calls of all mini-jobs at one AND node
    pub reply_jobs_total: u64,
    /// (T, R): the mini-jobs stop after T tries with fewer than one in R proven
    pub reply_giveup: (u32, u32),
    /// an AND leaf with at most this many replies not proven in the table skips its pass child (0: off)
    pub table_first: usize,
    /// MID calls of the final job of each reply the mini-jobs left open, when they left at most `reply_jobs_few`
    /// (0: no final jobs)
    pub reply_jobs_final: u64,
    /// the final jobs run only where the mini-jobs proved at least this many replies and left at most this many
    pub reply_jobs_few: usize,
}

impl Default for AndxOpts {
    /// Everything off: AND nodes expand exactly as before.
    fn default() -> Self {
        AndxOpts { reply_jobs: 0, reply_jobs_total: 2_000_000, reply_giveup: (16, 4), table_first: 0, reply_jobs_final: 0, reply_jobs_few: 8 }
    }
}

impl AndxOpts {
    /// Whether any of the options changes the expansion.
    pub fn active(&self) -> bool {
        self.reply_jobs > 0 || self.table_first > 0
    }

    /// The options in `args` (a command line); flags not given keep their defaults. Err: a flag with a missing or
    /// malformed value.
    pub fn from_args(args: &[String]) -> Result<AndxOpts, String> {
        let mut o = AndxOpts::default();
        let val = |k: &str| -> Result<Option<&str>, String> {
            match args.iter().position(|a| a == k) {
                None => Ok(None),
                Some(i) => args.get(i + 1).map(|v| Some(v.as_str())).ok_or_else(|| format!("{k} needs a value")),
            }
        };
        let num = |k: &str, v: &str| -> Result<u64, String> { v.trim().parse::<u64>().map_err(|_| format!("{k} {v}: not a number")) };
        if let Some(v) = val("--reply-jobs")? {
            o.reply_jobs = num("--reply-jobs", v)?;
        }
        if let Some(v) = val("--reply-jobs-total")? {
            o.reply_jobs_total = num("--reply-jobs-total", v)?;
        }
        if let Some(v) = val("--reply-giveup")? {
            let f: Vec<&str> = v.split(',').collect();
            let bad = || format!("--reply-giveup {v}: expected \"T,R\" (tries, ratio), R at least 1");
            if f.len() != 2 {
                return Err(bad());
            }
            let t = f[0].trim().parse::<u32>().map_err(|_| bad())?;
            let r = f[1].trim().parse::<u32>().map_err(|_| bad())?;
            if r == 0 {
                return Err(bad());
            }
            o.reply_giveup = (t, r);
        }
        if let Some(v) = val("--table-first")? {
            o.table_first = num("--table-first", v)? as usize;
        }
        if let Some(v) = val("--reply-jobs-final")? {
            o.reply_jobs_final = num("--reply-jobs-final", v)?;
        }
        if let Some(v) = val("--reply-jobs-few")? {
            o.reply_jobs_few = num("--reply-jobs-few", v)? as usize;
        }
        Ok(o)
    }
}

static ARGS: OnceLock<AndxOpts> = OnceLock::new();
static TEST: RwLock<Option<AndxOpts>> = RwLock::new(None);

/// The options in force: the test setter's, else the command line's (read once). A malformed flag is reported on
/// stderr and the options stay off (as the run's other flags fall back to their defaults).
pub fn get() -> AndxOpts {
    if let Some(o) = *TEST.read().unwrap_or_else(|e| e.into_inner()) {
        return o;
    }
    *ARGS.get_or_init(|| {
        let args: Vec<String> = std::env::args().collect();
        match AndxOpts::from_args(&args) {
            Ok(o) => {
                if o.active() {
                    eprintln!("AND expansion: {o:?}");
                }
                o
            }
            Err(e) => {
                eprintln!("AND expansion: {e}; the AND expansion options stay off");
                AndxOpts::default()
            }
        }
    })
}

/// Tests: the options from now on, process-wide (None: back to the command line's).
pub fn set_for_test(o: Option<AndxOpts>) {
    *TEST.write().unwrap_or_else(|e| e.into_inner()) = o;
}

/// Playout triage of the reply stage (GPU plan item B, docs/gpu-plan.md; src/triage.rs), all off by default:
///
/// * `--reply-gpu`: when a reply stage starts (after its table lookups), every reply gets a playout score, the
///   attacker's share of 64 games from the position after it (wins plus half the draws), from the GPU playout
///   kernel; each reply's score is logged with its outcome (one `reply triage` line per stage). Needed by the flags
///   below. A build without the `gpu` feature stops with a message, unless `--reply-gpu-cpu` is given.
/// * `--reply-order hard`: the explicit replies come back hardest first (lowest score) instead of `sym_replies`
///   order, so the tree makes the hardest one its first child, which gets the first job (`pick` gives ties to the
///   lower index). `--reply-order sym` is the default.
/// * `--reply-jobs-order easy`: the mini-jobs of `--reply-jobs` run easiest first (highest score; ties far from the
///   last move first) instead of far-first; the give-up rule is unchanged. `far` is the default.
/// * `--reply-skip-below S`: no mini-job for a reply scored below S (it becomes an explicit child, like a reply whose
///   mini-job failed or was not tried).
/// * `--reply-start-pn K`: an explicit reply with no table entry starts at proof number 1 + K x its hardness rank
///   among the explicit replies (0 for the easiest, 1 for the hardest), dn 1 (the tree's reply floor still applies).
///   0 (the default) is off.
/// * `--reply-wait-ms N`: how long a stage waits for its scores (default 2000); no answer in time leaves the stage as
///   it is without the flags (and is counted).
/// * `--reply-gpu-cpu`: the scores from CPU playouts (one more thread) instead of the GPU (tests); implies
///   `--reply-gpu`.
///
/// Like the options above they are read once from the command line and not saved with the tree. Soundness: the
/// scores change only the order of the mini-jobs and of the explicit replies, which replies get a mini-job, and the
/// starting numbers of unproven replies; a reply is proven only by the table, a re-checked replay or its own df-pn
/// job, as without them.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TriageOpts {
    /// score the replies at every reply stage
    pub score: bool,
    /// CPU playouts instead of the GPU
    pub cpu: bool,
    /// explicit replies hardest first
    pub order_hard: bool,
    /// mini-jobs easiest first
    pub jobs_easy: bool,
    /// no mini-job for a reply scored below this
    pub skip_below: Option<f32>,
    /// starting proof numbers of explicit replies without a table entry: 1 + K x hardness rank (0: off)
    pub start_pn: u32,
    /// wait for the scores, milliseconds
    pub wait_ms: u64,
    /// playouts per reply (64; not a flag, tests set it)
    pub playouts: usize,
}

impl Default for TriageOpts {
    /// Everything off: the reply stage as without the flags.
    fn default() -> Self {
        TriageOpts { score: false, cpu: false, order_hard: false, jobs_easy: false, skip_below: None, start_pn: 0, wait_ms: 2000, playouts: 64 }
    }
}

impl TriageOpts {
    /// The options in `args` (a command line); flags not given keep their defaults. Err: a flag with a missing or
    /// malformed value, or one that needs `--reply-gpu` without it.
    pub fn from_args(args: &[String]) -> Result<TriageOpts, String> {
        let mut o = TriageOpts::default();
        let has = |k: &str| args.iter().any(|a| a == k);
        let val = |k: &str| -> Result<Option<&str>, String> {
            match args.iter().position(|a| a == k) {
                None => Ok(None),
                Some(i) => args.get(i + 1).map(|v| Some(v.as_str())).ok_or_else(|| format!("{k} needs a value")),
            }
        };
        o.cpu = has("--reply-gpu-cpu");
        o.score = has("--reply-gpu") || o.cpu;
        if let Some(v) = val("--reply-order")? {
            o.order_hard = match v {
                "hard" => true,
                "sym" => false,
                _ => return Err(format!("--reply-order {v}: expected hard or sym")),
            };
        }
        if let Some(v) = val("--reply-jobs-order")? {
            o.jobs_easy = match v {
                "easy" => true,
                "far" => false,
                _ => return Err(format!("--reply-jobs-order {v}: expected easy or far")),
            };
        }
        if let Some(v) = val("--reply-skip-below")? {
            let s = v.trim().parse::<f32>().map_err(|_| format!("--reply-skip-below {v}: not a number"))?;
            if !(0.0..=1.0).contains(&s) {
                return Err(format!("--reply-skip-below {v}: a score from 0 to 1"));
            }
            o.skip_below = Some(s);
        }
        if let Some(v) = val("--reply-start-pn")? {
            o.start_pn = v.trim().parse::<u32>().map_err(|_| format!("--reply-start-pn {v}: not a number"))?;
            if o.start_pn > 1_000_000 {
                return Err(format!("--reply-start-pn {v}: at most 1000000"));
            }
        }
        if let Some(v) = val("--reply-wait-ms")? {
            o.wait_ms = v.trim().parse::<u64>().map_err(|_| format!("--reply-wait-ms {v}: not a number"))?;
        }
        if !o.score && (o.order_hard || o.jobs_easy || o.skip_below.is_some() || o.start_pn > 0) {
            return Err("--reply-order hard, --reply-jobs-order easy, --reply-skip-below and --reply-start-pn need --reply-gpu".to_string());
        }
        Ok(o)
    }
}

static TRIAGE_ARGS: OnceLock<TriageOpts> = OnceLock::new();
static TRIAGE_TEST: RwLock<Option<TriageOpts>> = RwLock::new(None);

/// The triage options in force: the test setter's, else the command line's (read once). A malformed flag, or
/// `--reply-gpu` on a build without the `gpu` feature (and without `--reply-gpu-cpu`), stops the process with a
/// message: a run that asked for the triage should not go on without it.
pub fn triage() -> TriageOpts {
    if let Some(o) = *TRIAGE_TEST.read().unwrap_or_else(|e| e.into_inner()) {
        return o;
    }
    *TRIAGE_ARGS.get_or_init(|| {
        let args: Vec<String> = std::env::args().collect();
        let o = match TriageOpts::from_args(&args) {
            Ok(o) => o,
            Err(e) => {
                eprintln!("reply triage: {e}");
                std::process::exit(2);
            }
        };
        if o.score && !o.cpu && !cfg!(all(feature = "gpu", not(target_arch = "wasm32"))) {
            eprintln!("reply triage: --reply-gpu needs a build with the gpu feature (cargo build --release --features gpu), or --reply-gpu-cpu for CPU playouts");
            std::process::exit(2);
        }
        if o.score {
            eprintln!("reply triage: {o:?}");
        }
        o
    })
}

/// Tests: the triage options from now on, process-wide (None: back to the command line's).
pub fn set_triage_for_test(o: Option<TriageOpts>) {
    *TRIAGE_TEST.write().unwrap_or_else(|e| e.into_inner()) = o;
}
