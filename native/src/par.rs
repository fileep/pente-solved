//! Parallel `dfpn-tree` runs: measurements and experiments, all off by default (`docs/lab/parallel.md`).
//!
//! * `--par-stats`: at the end of a run, per-worker times (waiting for the tree lock, holding it, idle with nothing
//!   to take, in jobs by kind, helping another worker's reply stage) and the tree's slack: how many other pieces of
//!   work it had open each time a worker took one (so how many more workers it could have fed), and the shared
//!   move cache's hits (with `--par-moves`).
//! * `--par-wake`: an idle worker waits on a condition variable that every applied result signals, instead of
//!   50 ms naps.
//! * `--par-log-unlocked`: a result's log lines are written after the tree lock is released.
//! * `--par-split 1|2`: the reply stage's mini-jobs (`--reply-jobs`, `--reply-jobs-final`) are shared out: other
//!   workers claim replies of a running stage and run their jobs (1: only workers the tree has no work for; 2:
//!   before taking tree work). The stage's owner waits for every claimed job, so the stage ends as a serial one
//!   would, with the give-up and total-budget rules counting every worker's jobs.
//! * `--par-moves N`: the workers share a move-list cache of about N entries (`SharedMoves`, as each worker's own
//!   `Dfpn::mcache`), so a list one worker made is not made again by another (a leaf's next job often goes to
//!   another worker, whose own cache is cold).
use crate::board::Position;
use crate::dfpn::{Dfpn, Table};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock, RwLock};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ParOpts {
    pub stats: bool,
    pub wake: bool,
    pub log_unlocked: bool,
    pub split: u8,
    pub moves: usize,
    /// `--par-spec-shift S`: a leaf job taken off the most-proving line (a worker's pick when the line's own leaf is
    /// held by another) gets its budget divided by 2^S, so speculative work returns to the tree sooner (0: off)
    pub spec_shift: u8,
}

impl ParOpts {
    pub fn from_args(args: &[String]) -> ParOpts {
        fn get<T: std::str::FromStr>(args: &[String], k: &str, d: T) -> T {
            args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).and_then(|v| v.parse().ok()).unwrap_or(d)
        }
        let has = |k: &str| args.iter().any(|a| a == k);
        ParOpts { stats: has("--par-stats"), wake: has("--par-wake"), log_unlocked: has("--par-log-unlocked"), split: get(args, "--par-split", 0u8).min(2), moves: get(args, "--par-moves", 0usize), spec_shift: get(args, "--par-spec-shift", 0u8).min(8) }
    }
    pub fn active(&self) -> bool {
        *self != ParOpts::default()
    }
}

static ARGS: OnceLock<ParOpts> = OnceLock::new();
static TEST: RwLock<Option<ParOpts>> = RwLock::new(None);

/// The options in force: the test setter's, else the command line's (read once).
pub fn get() -> ParOpts {
    if let Some(o) = *TEST.read().unwrap_or_else(|e| e.into_inner()) {
        return o;
    }
    *ARGS.get_or_init(|| ParOpts::from_args(&std::env::args_os().map(|a| a.to_string_lossy().into_owned()).collect::<Vec<_>>()))
}

/// Tests: the options from now on, process-wide (None: back to the command line's).
pub fn set_for_test(o: Option<ParOpts>) {
    *TEST.write().unwrap_or_else(|e| e.into_inner()) = o;
}

/// Kinds of work a worker does, for `WorkerStats` (the tree's `Act`s, then helping a reply stage).
pub const KINDS: [&str; 8] = ["eval", "expand-or", "widen", "expand-and", "replay", "activate", "push", "help"];
pub const HELP: usize = 7;

/// One worker's times (seconds) and counts over a run.
#[derive(Clone, Debug, Default)]
pub struct WorkerStats {
    /// waiting for the tree lock, holding it, idle (nothing to take), naps or waits while idle
    pub wait: f64,
    pub hold: f64,
    pub idle: f64,
    pub naps: u64,
    /// per kind: pieces of work, seconds in them, MID calls they reported
    pub n: [u64; 8],
    pub secs: [f64; 8],
    pub calls: [u64; 8],
    /// pieces of work the tree had open besides the one taken (16: 16 or more)
    pub slack: [u64; 17],
    /// waiting for helpers to finish the replies they claimed (a stage owner)
    pub owner_wait: f64,
    /// pieces of work taken on a position (canonical key) another worker's job was on at that moment, of all taken
    pub dup: u64,
    pub takes: u64,
    /// pieces of work taken off the most-proving line (another worker held its leaf)
    pub spec: u64,
}

/// The canonical keys of the positions the workers' jobs are on (`--par-stats`): how often a worker takes a
/// transposition of a position another worker is searching (the same work twice at once).
#[derive(Default)]
pub struct InFlight(Mutex<HashMap<u64, u32>>);

impl InFlight {
    /// Notes a job on `key`; true if another job was on it.
    pub fn enter(&self, key: u64) -> bool {
        let mut m = self.0.lock().unwrap();
        let c = m.entry(key).or_insert(0);
        *c += 1;
        *c > 1
    }
    pub fn leave(&self, key: u64) {
        let mut m = self.0.lock().unwrap();
        if let Some(c) = m.get_mut(&key) {
            *c -= 1;
            if *c == 0 {
                m.remove(&key);
            }
        }
    }
}

/// Lines summing up the workers' stats over a run of `wall` seconds.
pub fn report(ws: &[WorkerStats], wall: f64, moves: Option<&SharedMoves>) -> Vec<String> {
    let mut out = Vec::new();
    let mut tot = WorkerStats::default();
    for (w, s) in ws.iter().enumerate() {
        let busy: f64 = s.secs.iter().sum();
        out.push(format!(
            "par-stats w{w}: busy {busy:.1} s ({:.1}%), lock wait {:.3} s, lock held {:.3} s, idle {:.1} s ({} naps), owner wait {:.1} s",
            100.0 * busy / wall.max(1e-9),
            s.wait,
            s.hold,
            s.idle,
            s.naps,
            s.owner_wait
        ));
        tot.wait += s.wait;
        tot.hold += s.hold;
        tot.idle += s.idle;
        tot.naps += s.naps;
        tot.owner_wait += s.owner_wait;
        tot.dup += s.dup;
        tot.spec += s.spec;
        tot.takes += s.takes;
        for k in 0..8 {
            tot.n[k] += s.n[k];
            tot.secs[k] += s.secs[k];
            tot.calls[k] += s.calls[k];
        }
        for k in 0..17 {
            tot.slack[k] += s.slack[k];
        }
    }
    let busy: f64 = tot.secs.iter().sum();
    let n = ws.len().max(1) as f64;
    out.push(format!(
        "par-stats all {} workers, {wall:.1} s: busy {:.1}% of worker time, lock wait {:.3}%, lock held {:.3}%, idle {:.2}%, owner wait {:.2}%",
        ws.len(),
        100.0 * busy / (n * wall).max(1e-9),
        100.0 * tot.wait / (n * wall).max(1e-9),
        100.0 * tot.hold / (n * wall).max(1e-9),
        100.0 * tot.idle / (n * wall).max(1e-9),
        100.0 * tot.owner_wait / (n * wall).max(1e-9)
    ));
    let kinds: Vec<String> = (0..8).filter(|&k| tot.n[k] > 0).map(|k| format!("{} {} in {:.1} s, {} calls", KINDS[k], tot.n[k], tot.secs[k], tot.calls[k])).collect();
    out.push(format!("par-stats work: {}", kinds.join("; ")));
    out.push(format!("par-stats in-flight transpositions: {} of {} pieces of work taken were on a position another worker's job was on; {} were off the most-proving line", tot.dup, tot.takes, tot.spec));
    let taken: u64 = tot.slack.iter().sum();
    if taken > 0 {
        let mean = tot.slack.iter().enumerate().map(|(k, &c)| k as f64 * c as f64).sum::<f64>() / taken as f64;
        let at_least = |m: usize| 100.0 * tot.slack[m..].iter().sum::<u64>() as f64 / taken as f64;
        out.push(format!(
            "par-stats slack (other pieces of work open when one was taken, capped at 16): mean {mean:.1}; at least 1: {:.0}%, 3: {:.0}%, 7: {:.0}%, 11: {:.0}%, 16: {:.0}%; histogram {:?}",
            at_least(1),
            at_least(3),
            at_least(7),
            at_least(11),
            at_least(16),
            tot.slack
        ));
    }
    if let Some(m) = moves {
        out.push(m.report());
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// The shared reply stage (`--par-split`).

pub const FREE: u8 = 0;
pub const RUNNING: u8 = 1;
pub const PROVEN_JOB: u8 = 2;
pub const FAILED: u8 = 3;
pub const PROVEN_TABLE: u8 = 4;
pub const DISPROVED: u8 = 5;

pub const WHY_ALL: u8 = 0;
pub const WHY_TOTAL: u8 = 1;
pub const WHY_GAVE_UP: u8 = 2;
pub const WHY_DISPROVED: u8 = 3;

/// One round of a reply stage's mini-jobs, open to other workers: the replies in the order they are tried, and
/// what became of each.
pub struct Stage {
    table: usize,
    pub pos: Position,
    att: u8,
    width: u8,
    pub moves: Vec<u16>,
    budget: u64,
    giveup: Option<(u32, u32)>,
    total: u64,
    next: AtomicUsize,
    pub status: Vec<AtomicU8>,
    pub tries: AtomicU32,
    pub hits: AtomicU32,
    pub calls: AtomicU64,
    pub helper_calls: AtomicU64,
    closed: AtomicBool,
    pub why: AtomicU8,
    running: AtomicUsize,
}

static BOARD: Mutex<Vec<Arc<Stage>>> = Mutex::new(Vec::new());

impl Stage {
    #[allow(clippy::too_many_arguments)]
    pub fn new(tt: &Table, pos: &Position, att: u8, width: u8, moves: Vec<u16>, budget: u64, giveup: Option<(u32, u32)>, total: u64) -> Stage {
        let status = (0..moves.len()).map(|_| AtomicU8::new(FREE)).collect();
        Stage {
            table: tt as *const Table as usize,
            pos: pos.clone(),
            att,
            width,
            moves,
            budget,
            giveup,
            total,
            next: AtomicUsize::new(0),
            status,
            tries: AtomicU32::new(0),
            hits: AtomicU32::new(0),
            calls: AtomicU64::new(0),
            helper_calls: AtomicU64::new(0),
            closed: AtomicBool::new(false),
            why: AtomicU8::new(WHY_ALL),
            running: AtomicUsize::new(0),
        }
    }

    fn close(&self, why: u8) {
        if !self.closed.swap(true, SeqCst) {
            self.why.store(why, SeqCst);
        }
    }

    fn open_work(&self) -> bool {
        !self.closed.load(SeqCst) && self.next.load(SeqCst) < self.moves.len()
    }

    /// Claims the next reply and runs its job with `d`. False: nothing left to claim (or the stage closed).
    pub fn work_one(&self, d: &mut Dfpn, tt: &Table, stop: &AtomicBool, helper: bool) -> bool {
        self.running.fetch_add(1, SeqCst);
        let r = self.claim_and_run(d, tt, stop, helper);
        self.running.fetch_sub(1, SeqCst);
        r
    }

    fn claim_and_run(&self, d: &mut Dfpn, tt: &Table, stop: &AtomicBool, helper: bool) -> bool {
        use crate::ptree::{Prior, prior};
        if self.closed.load(SeqCst) || stop.load(Relaxed) {
            return false;
        }
        let j = self.next.fetch_add(1, SeqCst);
        if j >= self.moves.len() {
            return false;
        }
        // the serial stage's rules, checked before each job: the total budget, then the give-up rule
        if self.calls.load(SeqCst) >= self.total {
            self.close(WHY_TOTAL);
            return false;
        }
        if let Some((gt, gr)) = self.giveup {
            let (t, h) = (self.tries.load(SeqCst), self.hits.load(SeqCst));
            if t >= gt && (h as u64) * (gr as u64) < t as u64 {
                self.close(WHY_GAVE_UP);
                return false;
            }
        }
        let mut q = self.pos.clone();
        q.make(self.moves[j] as usize);
        match prior(tt, &q, self.att, self.width) {
            Prior::Proven(_) => {
                self.status[j].store(PROVEN_TABLE, SeqCst);
                return true;
            }
            Prior::Disproved => {
                self.status[j].store(DISPROVED, SeqCst);
                self.close(WHY_DISPROVED);
                return false;
            }
            _ => {}
        }
        self.tries.fetch_add(1, SeqCst);
        self.status[j].store(RUNNING, SeqCst);
        let c = d.stats.mid_calls;
        d.limit = c + self.budget;
        let r = d.solve(&mut q);
        let used = d.stats.mid_calls - c;
        self.calls.fetch_add(used, SeqCst);
        if helper {
            self.helper_calls.fetch_add(used, SeqCst);
        }
        if stop.load(Relaxed) {
            self.status[j].store(FAILED, SeqCst);
            return false;
        }
        match prior(tt, &q, self.att, self.width) {
            Prior::Disproved => {
                self.status[j].store(DISPROVED, SeqCst);
                self.close(WHY_DISPROVED);
                return false;
            }
            Prior::Proven(_) => {}
            _ if r == Some(true) => {}
            _ => {
                self.status[j].store(FAILED, SeqCst);
                return true;
            }
        }
        self.hits.fetch_add(1, SeqCst);
        self.status[j].store(PROVEN_JOB, SeqCst);
        true
    }

    /// The owner's run of a stage: published to the helpers, worked through, closed, and waited for. Returns the
    /// seconds spent waiting for helpers.
    pub fn run_owned(self: &Arc<Stage>, d: &mut Dfpn, tt: &Table, stop: &AtomicBool) -> f64 {
        BOARD.lock().unwrap().push(self.clone());
        while self.work_one(d, tt, stop, false) {}
        self.closed.store(true, SeqCst);
        BOARD.lock().unwrap().retain(|s| !Arc::ptr_eq(s, self));
        let t0 = Instant::now();
        while self.running.load(SeqCst) > 0 {
            std::thread::sleep(Duration::from_millis(2));
        }
        t0.elapsed().as_secs_f64()
    }
}

/// A worker's help: one reply job of a running stage on table `tt` (none open: None). Returns (seconds, MID calls).
pub fn help_one(d: &mut Dfpn, tt: &Table, stop: &AtomicBool) -> Option<(f64, u64)> {
    let st = {
        let b = BOARD.lock().unwrap();
        b.iter().find(|s| s.table == tt as *const Table as usize && s.open_work()).cloned()
    }?;
    let (t0, c0) = (Instant::now(), d.stats.mid_calls);
    if !st.work_one(d, tt, stop, true) && d.stats.mid_calls == c0 {
        return None;
    }
    Some((t0.elapsed().as_secs_f64(), d.stats.mid_calls - c0))
}

thread_local! {
    /// MID calls other workers spent on this worker's reply stage (added to the job's reported calls)
    static EXTRA: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// seconds this worker waited for helpers
    static OWNER_WAIT: std::cell::Cell<f64> = const { std::cell::Cell::new(0.0) };
}

pub fn add_extra_calls(c: u64, wait: f64) {
    EXTRA.with(|x| x.set(x.get() + c));
    OWNER_WAIT.with(|x| x.set(x.get() + wait));
}

/// The helpers' MID calls on this worker's stages since the last call.
pub fn take_extra() -> u64 {
    EXTRA.with(|x| x.replace(0))
}

/// The seconds this worker waited for helpers since the last call.
pub fn take_owner_wait() -> f64 {
    OWNER_WAIT.with(|x| x.replace(0.0))
}

// ---------------------------------------------------------------------------------------------------------------
// The shared move cache (`--par-moves`).

const SHARDS: usize = 64;

/// Move lists by position key (`Position::keys[0]`, as `Dfpn::mcache`), shared by a run's workers: 64 shards, each
/// a mutex over a map that is cleared when full (as the workers' own caches are).
pub struct SharedMoves {
    shards: Vec<Mutex<HashMap<u64, Arc<(Vec<(u16, u32)>, bool)>>>>,
    cap: usize,
    pub hits: AtomicU64,
    pub misses: AtomicU64,
    pub puts: AtomicU64,
    pub term_hits: AtomicU64,
    pub clears: AtomicU64,
}

impl SharedMoves {
    pub fn new(entries: usize) -> SharedMoves {
        SharedMoves {
            shards: (0..SHARDS).map(|_| Mutex::new(HashMap::new())).collect(),
            cap: (entries / SHARDS).max(16),
            hits: AtomicU64::new(0),
            misses: AtomicU64::new(0),
            puts: AtomicU64::new(0),
            term_hits: AtomicU64::new(0),
            clears: AtomicU64::new(0),
        }
    }
    #[inline]
    fn shard(&self, key: u64) -> &Mutex<HashMap<u64, Arc<(Vec<(u16, u32)>, bool)>>> {
        &self.shards[(key >> 58) as usize % SHARDS]
    }
    pub fn get(&self, key: u64) -> Option<Arc<(Vec<(u16, u32)>, bool)>> {
        let r = self.shard(key).lock().unwrap().get(&key).cloned();
        if r.is_some() {
            self.hits.fetch_add(1, Relaxed);
        } else {
            self.misses.fetch_add(1, Relaxed);
        }
        r
    }
    pub fn contains(&self, key: u64) -> bool {
        let r = self.shard(key).lock().unwrap().contains_key(&key);
        if r {
            self.term_hits.fetch_add(1, Relaxed);
        }
        r
    }
    pub fn put(&self, key: u64, ms: &[(u16, u32)], full: bool) {
        let mut s = self.shard(key).lock().unwrap();
        if s.len() >= self.cap {
            s.clear();
            self.clears.fetch_add(1, Relaxed);
        }
        s.insert(key, Arc::new((ms.to_vec(), full)));
        self.puts.fetch_add(1, Relaxed);
    }
    pub fn report(&self) -> String {
        let (h, m) = (self.hits.load(Relaxed), self.misses.load(Relaxed));
        format!(
            "par-stats shared moves: {h} hits / {} lookups ({:.1}%) after the workers' own caches missed, {} terminal skips, {} lists stored, {} shard clears",
            h + m,
            100.0 * h as f64 / (h + m).max(1) as f64,
            self.term_hits.load(Relaxed),
            self.puts.load(Relaxed),
            self.clears.load(Relaxed)
        )
    }
}
