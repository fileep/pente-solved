//! Playout triage of the proof tree's reply stage (GPU plan item B, docs/gpu-plan.md): at an AND node, the GPU plays
//! 64 games from the position after every reply, and the attacker's score there (wins plus half the draws, over the
//! games) says how hard the reply is likely to be. The reply stage (`ptree::reply_stage`) uses the scores, under the
//! flags of `andx::TriageOpts` (all off by default), to order its mini-jobs, to skip the mini-jobs of replies that
//! look hopeless, to order the explicit replies hardest first and to give them starting proof numbers.
//!
//! The playouts run on a process-wide `rank::Ranker` of this module's own (the existing playout kernel,
//! kernels/rollout.cu, unchanged; CPU playouts with `--reply-gpu-cpu`): one request per reply stage, about 356
//! positions and 23,000 games. Results are cached by child key and seeded by it, so a reply's score does not depend
//! on batching, timing or which thread asked; only a request that times out (`--reply-wait-ms`) makes a run depend on
//! timing, and it is counted.
//!
//! Soundness: a score is a hint. It never proves or disproves a reply; nothing here writes to the table. A reply is
//! proven only by the table, a re-checked replay or its own df-pn job, as without the flags.

use crate::board::*;
use crate::rank::{RankConfig, Ranker};
use std::cell::RefCell;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

/// A reply's fate in its stage (first byte: the stage, second: the final job if it had one).
pub mod fate {
    /// proven by the table at the stage's lookups (or at once by the rules)
    pub const TABLE: u8 = b't';
    /// proven by replaying the pass proof
    pub const REPLAY: u8 = b'r';
    /// proven by the table before its (mini or final) job: by an earlier job of the stage or another worker
    pub const MEANWHILE: u8 = b'm';
    /// mini-job proved it / failed
    pub const PROVEN: u8 = b'p';
    pub const FAILED: u8 = b'f';
    /// final job proved it / failed
    pub const FINAL_PROVEN: u8 = b'P';
    pub const FINAL_FAILED: u8 = b'F';
    /// no mini-job: scored below `--reply-skip-below`
    pub const SKIPPED: u8 = b's';
    /// not tried (no jobs, give-up, total budget used)
    pub const NOT_TRIED: u8 = b'n';
    /// no final job
    pub const NONE: u8 = b'-';
}

/// One reply stage as the triage saw it (the last one of each thread, for `gpu_triage`).
#[derive(Clone, Debug, Default)]
pub struct StageRecord {
    /// the AND position's moves
    pub line: Vec<usize>,
    /// the replies (`sym_replies` order), their scores (None: not scored), fates and job seconds
    pub replies: Vec<u16>,
    pub scores: Option<Vec<f32>>,
    pub fates: Vec<[u8; 2]>,
    pub secs: Vec<f32>,
    /// time waited for the scores, milliseconds
    pub wait_ms: f64,
    /// the explicit replies in the order the stage returned them
    pub explicit: Vec<u16>,
}

thread_local! {
    static LAST: RefCell<Option<StageRecord>> = const { RefCell::new(None) };
}

/// The calling thread's last recorded reply stage (taken: a second call gives None).
pub fn take_record() -> Option<StageRecord> {
    LAST.with(|l| l.borrow_mut().take())
}

/// Records a stage for `take_record` (reply_stage, with `--reply-gpu`).
pub fn record(r: StageRecord) {
    LAST.with(|l| *l.borrow_mut() = Some(r));
}

#[derive(Default)]
struct Counters {
    requests: AtomicU64,
    answered: AtomicU64,
    /// no answer in time, or the backend failed
    unanswered: AtomicU64,
    /// requests while the playouts were unavailable (the GPU did not open)
    unavailable: AtomicU64,
    replies: AtomicU64,
    wait_us: AtomicU64,
    max_wait_us: AtomicU64,
}

static C: OnceLock<Counters> = OnceLock::new();
static SERVICE: OnceLock<Option<Arc<Ranker>>> = OnceLock::new();

fn counters() -> &'static Counters {
    C.get_or_init(Counters::default)
}

/// Requests between two service lines on stderr.
const REPORT_EVERY: u64 = 25;

/// The process-wide playout service, started at the first request (GPU, or CPU with `--reply-gpu-cpu`). None: the
/// GPU did not open; every request then gets None (the stages run as without the flags) and the reason is printed
/// once.
fn service(tournament: bool) -> Option<&'static Arc<Ranker>> {
    SERVICE
        .get_or_init(|| {
            let o = crate::andx::triage();
            let cfg = RankConfig { playouts: o.playouts.max(1), tournament, cpu_threads: 1, ..RankConfig::default() };
            let t0 = Instant::now();
            let (r, why) = Ranker::start(cfg, !o.cpu);
            if let Some(w) = why {
                eprintln!("reply triage: GPU unavailable ({w}); the replies are not scored (the reply stages run as without --reply-gpu)");
                return None;
            }
            eprintln!("reply triage: playouts on {} ({:.1} s to start), {} games per reply, wait {} ms", r.backend, t0.elapsed().as_secs_f64(), r.config().playouts, o.wait_ms);
            Some(r)
        })
        .as_ref()
}

/// The attacker's score in playout results [draws, Player 1 wins, Player 2 wins]: wins plus half the draws, over the
/// games (0.5 for no games).
pub fn score_of(w: &[u32; 3], att: u8) -> f32 {
    let n = w[0] as f64 + w[1] as f64 + w[2] as f64;
    if n == 0.0 {
        return 0.5;
    }
    ((w[att as usize] as f64 + 0.5 * w[0] as f64) / n) as f32
}

/// The attacker's playout score after each reply of `replies` at AND position `pos` (the defender to move): wins plus
/// half the draws, over the games (a reply that ends the game counts all games for its winner). None: not answered
/// within `wait`, or the playouts are unavailable; the caller then does as without the flags.
pub fn scores(pos: &Position, att: u8, replies: &[u16], wait: Duration) -> Option<Vec<f32>> {
    let c = counters();
    let k = c.requests.fetch_add(1, Relaxed) + 1;
    let Some(r) = service(pos.tournament) else {
        c.unavailable.fetch_add(1, Relaxed);
        return None;
    };
    let cells: Vec<usize> = replies.iter().map(|&m| m as usize).collect();
    let t = Instant::now();
    let res = r.rank(&mut pos.clone(), &cells, wait);
    let us = t.elapsed().as_micros() as u64;
    c.wait_us.fetch_add(us, Relaxed);
    c.max_wait_us.fetch_max(us, Relaxed);
    let out = match res {
        Some(v) if v.len() == replies.len() => {
            c.answered.fetch_add(1, Relaxed);
            c.replies.fetch_add(replies.len() as u64, Relaxed);
            Some(v.iter().map(|w| score_of(w, att)).collect())
        }
        _ => {
            c.unanswered.fetch_add(1, Relaxed);
            None
        }
    };
    if k == 1 || k % REPORT_EVERY == 0 {
        eprintln!("{}", summary());
    }
    out
}

/// One line of the triage's counters and its playout service's.
pub fn summary() -> String {
    let c = counters();
    let req = c.requests.load(Relaxed);
    let mut s = format!(
        "reply triage service: {req} requests, {} answered, {} unanswered, {} without playouts, {} replies scored; waits {:.1} ms on average, {:.1} ms at most",
        c.answered.load(Relaxed),
        c.unanswered.load(Relaxed),
        c.unavailable.load(Relaxed),
        c.replies.load(Relaxed),
        c.wait_us.load(Relaxed) as f64 / 1e3 / req.max(1) as f64,
        c.max_wait_us.load(Relaxed) as f64 / 1e3
    );
    if let Some(Some(r)) = SERVICE.get() {
        s.push_str("; ");
        s.push_str(&r.summary());
    }
    s
}

/// The stage's `reply triage` line: each reply with its score (thousandths, `-` unscored) and fate, as
/// `CELL:SCORE:FATES`.
pub fn stage_line(r: &StageRecord) -> String {
    let path = r.line.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
    let body: Vec<String> = r
        .replies
        .iter()
        .enumerate()
        .map(|(k, &m)| {
            let s = r.scores.as_ref().map_or("-".to_string(), |s| format!("{}", (s[k] * 1000.0).round() as i32));
            let f = r.fates[k];
            let fs = if f[1] == fate::NONE { (f[0] as char).to_string() } else { format!("{}{}", f[0] as char, f[1] as char) };
            format!("{}:{s}:{fs}", cell_name(m as usize))
        })
        .collect();
    format!(
        "reply triage [{path}]: {} replies, {} explicit, {} in {:.0} ms; {}",
        r.replies.len(),
        r.explicit.len(),
        if r.scores.is_some() { "scored" } else { "not scored" },
        r.wait_ms,
        body.join(" ")
    )
}

/// The ranks of `scores[k]` for `k` in `idx` by hardness, from 0 (the easiest, highest score) to 1 (the hardest): the
/// share of the others that score strictly higher (ties share a rank). A single reply ranks 0.
pub fn hardness_ranks(scores: &[f32], idx: &[usize]) -> Vec<f64> {
    let n = idx.len();
    if n <= 1 {
        return vec![0.0; n];
    }
    idx.iter().map(|&a| idx.iter().filter(|&&b| scores[b] > scores[a]).count() as f64 / (n - 1) as f64).collect()
}

/// The starting proof number of an explicit reply of hardness rank `rank` (0 to 1) under `--reply-start-pn K`:
/// 1 + K x rank, rounded, at least 1 and below `INF`.
pub fn start_pn(k: u32, rank: f64) -> u32 {
    let v = 1.0 + k as f64 * rank.clamp(0.0, 1.0);
    (v.round() as u64).clamp(1, crate::dfpn::INF as u64 - 1) as u32
}
