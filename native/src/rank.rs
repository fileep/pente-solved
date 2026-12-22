//! Playout ranking service for df-pn's attacker move ordering (`--gpu-order`).
//!
//! One thread owns the playout engine: the CUDA context (kernels/rollout.cu) with the `gpu` feature and a GPU, else
//! CPU playouts (`rollout::rollout`, the same policy). Search threads submit a position with its candidate moves
//! and wait; the service runs the children of every request waiting at that moment in one batch (one kernel
//! launch), and caches each child's result by the child position's key, so a position met again (another path,
//! another thread, another width) costs nothing.
//!
//! Results are deterministic: game j from a child position draws its random numbers from a seed made of the
//! child's key and j alone, so a child's counts do not depend on the batch it ran in, on thread timing or on
//! which thread asked first. Waiting (`RankHook::wait`) has a timeout; a request that times out keeps the static
//! order (the result still lands in the cache for the next request) and is counted, since it makes a run depend
//! on timing. A wait also ends when the asking search is told to stop or reaches its deadline, and at once when
//! the service fails or its thread dies (every job is answered, also when it is dropped unanswered).
//!
//! The GPU kernel's set-up encoding (`gpu::encode_position`) gives the tournament rule's third-move restriction
//! the same cells as the CPU playouts; the benchmarks and the solve use the free rule.
//!
//! Soundness: the hook only reorders the attacker's candidates before they are cut to the width. Which attacker
//! moves are searched never affects soundness (a proof needs one winning attacker move, and every one is
//! searched against the defender's full list); the defender's lists and the replays are untouched.

use crate::board::*;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub struct RankConfig {
    /// playouts per child position
    pub playouts: usize,
    /// sampling sharpness of the playout policy (as `pente rollouts --sharp`)
    pub sharp: f32,
    pub max_plies: i32,
    pub tournament: bool,
    pub seed: u64,
    /// child positions per batch at most
    pub max_batch: usize,
    /// threads of the CPU backend
    pub cpu_threads: usize,
}

impl Default for RankConfig {
    fn default() -> Self {
        RankConfig { playouts: 128, sharp: 1.0, max_plies: 300, tournament: true, seed: 0x5EED_0F_C0FFEE, max_batch: 4096, cpu_threads: 1 }
    }
}

/// Counters of the service (all threads).
#[derive(Default)]
struct Counters {
    requests: AtomicU64,
    /// children asked for, and those answered from the cache (or by a win at once)
    children: AtomicU64,
    cached: AtomicU64,
    batches: AtomicU64,
    /// child positions run, games played, plies played
    run: AtomicU64,
    games: AtomicU64,
    plies: AtomicU64,
    /// time the backend spent on batches
    busy_us: AtomicU64,
    timeouts: AtomicU64,
    /// waits given up because the asking search stopped or reached its deadline
    abandoned: AtomicU64,
    errors: AtomicU64,
}

/// How often a waiting search thread looks at its stop flag and deadline.
const SLICE: Duration = Duration::from_millis(100);

/// Batches slower than this on average (over 64) draw one warning: another process is likely using the GPU.
const SLOW_BATCH_US: u64 = 50_000;

struct Slot {
    m: Mutex<Option<Vec<[u32; 3]>>>,
    cv: Condvar,
}

struct Job {
    parent: Box<Position>,
    /// (cell, child key) of the children not in the cache when asked
    kids: Vec<(u16, u64)>,
    slot: Arc<Slot>,
    answered: bool,
}

impl Job {
    /// Answers the waiter: a result per kid, or an empty vector when the backend failed.
    fn answer(&mut self, v: Vec<[u32; 3]>) {
        *self.slot.m.lock().unwrap_or_else(|e| e.into_inner()) = Some(v);
        self.slot.cv.notify_all();
        self.answered = true;
    }
}

impl Drop for Job {
    /// A job dropped unanswered (the service thread died with it queued or in its batch) wakes its waiter at once
    /// with the failure answer, instead of leaving it asleep until its timeout.
    fn drop(&mut self) {
        if !self.answered {
            self.answer(Vec::new());
        }
    }
}

struct Shared {
    cfg: RankConfig,
    cache: Vec<Mutex<HashMap<u64, [u32; 3]>>>,
    c: Counters,
    t0: Instant,
}

impl Shared {
    fn shard(&self, key: u64) -> &Mutex<HashMap<u64, [u32; 3]>> {
        &self.cache[(key >> 58) as usize & (self.cache.len() - 1)]
    }
    fn get(&self, key: u64) -> Option<[u32; 3]> {
        self.shard(key).lock().unwrap().get(&key).copied()
    }
}

/// The service: a handle for search threads (cheap to share through an `Arc`).
pub struct Ranker {
    tx: Mutex<mpsc::Sender<Job>>,
    sh: Arc<Shared>,
    /// "GPU <name>" or "CPU (n threads)"
    pub backend: String,
}

impl std::fmt::Debug for Ranker {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Ranker({}, {:?})", self.backend, self.sh.cfg)
    }
}

fn mix64(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

enum Backend {
    #[cfg(all(feature = "gpu", not(target_arch = "wasm32")))]
    Gpu(crate::gpu::Gpu),
    Cpu,
}

impl Ranker {
    /// Starts the service on the GPU when `gpu` is set and one is usable (the reason is returned when not), else
    /// on the CPU.
    pub fn start(cfg: RankConfig, gpu: bool) -> (Arc<Ranker>, Option<String>) {
        if gpu {
            match Ranker::spawn(cfg.clone(), true) {
                Ok(r) => return (r, None),
                Err(e) => return (Ranker::spawn(cfg, false).expect("CPU backend"), Some(e)),
            }
        }
        (Ranker::spawn(cfg, false).expect("CPU backend"), None)
    }

    fn spawn(cfg: RankConfig, gpu: bool) -> Result<Arc<Ranker>, String> {
        let sh = Arc::new(Shared { cfg, cache: (0..16).map(|_| Mutex::new(HashMap::new())).collect(), c: Counters::default(), t0: Instant::now() });
        let (tx, rx) = mpsc::channel::<Job>();
        let (ready_tx, ready_rx) = mpsc::channel::<Result<String, String>>();
        let sh2 = sh.clone();
        std::thread::Builder::new()
            .name("rank-service".into())
            .spawn(move || {
                // the CUDA context is made and used on this thread only
                let backend = if gpu { Ranker::open_gpu() } else { Ok(Backend::Cpu) };
                let backend = match backend {
                    Ok(b) => b,
                    Err(e) => {
                        let _ = ready_tx.send(Err(e));
                        return;
                    }
                };
                let name = match &backend {
                    #[cfg(all(feature = "gpu", not(target_arch = "wasm32")))]
                    Backend::Gpu(g) => format!("GPU {}", g.name),
                    Backend::Cpu => format!("CPU ({} threads)", sh2.cfg.cpu_threads.max(1)),
                };
                let _ = ready_tx.send(Ok(name));
                serve(&sh2, &backend, rx);
            })
            .map_err(|e| e.to_string())?;
        let backend = ready_rx.recv().map_err(|e| e.to_string())??;
        Ok(Arc::new(Ranker { tx: Mutex::new(tx), sh, backend }))
    }

    #[cfg(all(feature = "gpu", not(target_arch = "wasm32")))]
    fn open_gpu() -> Result<Backend, String> {
        crate::gpu::Gpu::new().map(Backend::Gpu)
    }
    #[cfg(not(all(feature = "gpu", not(target_arch = "wasm32"))))]
    fn open_gpu() -> Result<Backend, String> {
        Err("built without the gpu feature".into())
    }

    pub fn config(&self) -> &RankConfig {
        &self.sh.cfg
    }

    /// Playout results [draws, Player 1 wins, Player 2 wins] of the position after each move of `cands` in
    /// `pos` (immediate wins count as all games won). None: not answered within `wait` (the request still
    /// completes and fills the cache), or the backend failed.
    pub fn rank(&self, pos: &mut Position, cands: &[usize], wait: Duration) -> Option<Vec<[u32; 3]>> {
        self.rank_until(pos, cands, wait, None, None)
    }

    /// As `rank`, but the wait also ends (None) as soon as `stop` is set or `deadline` passes: the search that
    /// asked is ending, and should not sit out the rest of `wait`.
    pub fn rank_until(&self, pos: &mut Position, cands: &[usize], wait: Duration, stop: Option<&AtomicBool>, deadline: Option<Instant>) -> Option<Vec<[u32; 3]>> {
        let sh = &self.sh;
        sh.c.requests.fetch_add(1, Relaxed);
        sh.c.children.fetch_add(cands.len() as u64, Relaxed);
        let n = sh.cfg.playouts.max(1) as u32;
        let mut out: Vec<Option<[u32; 3]>> = Vec::with_capacity(cands.len());
        let mut kids: Vec<(u16, u64)> = Vec::new();
        for &c in cands {
            pos.make(c);
            let key = pos.keys[0];
            let r = if pos.winner != 0 {
                let mut w = [0u32; 3];
                w[pos.winner as usize] = n;
                Some(w)
            } else {
                sh.get(key)
            };
            pos.undo();
            if r.is_none() && !kids.iter().any(|k| k.1 == key) {
                kids.push((c as u16, key));
            }
            out.push(r);
        }
        sh.c.cached.fetch_add((cands.len() - kids.len()) as u64, Relaxed);
        if !kids.is_empty() {
            let slot = Arc::new(Slot { m: Mutex::new(None), cv: Condvar::new() });
            let job = Job { parent: Box::new(pos.clone()), kids: kids.clone(), slot: slot.clone(), answered: false };
            if let Err(mpsc::SendError(mut job)) = self.tx.lock().unwrap().send(job) {
                // the service thread is gone
                job.answered = true;
                sh.c.errors.fetch_add(1, Relaxed);
                return None;
            }
            let until = Instant::now() + wait;
            let mut g = slot.m.lock().unwrap_or_else(|e| e.into_inner());
            while g.is_none() {
                let now = Instant::now();
                if now >= until {
                    sh.c.timeouts.fetch_add(1, Relaxed);
                    return None;
                }
                if stop.is_some_and(|s| s.load(Relaxed)) || deadline.is_some_and(|d| now >= d) {
                    sh.c.abandoned.fetch_add(1, Relaxed);
                    return None;
                }
                // in slices, to see `stop` and `deadline`; the service answers every job, also when it fails or dies
                g = slot.cv.wait_timeout(g, (until - now).min(SLICE)).unwrap_or_else(|e| e.into_inner()).0;
            }
            let res = g.take().unwrap();
            if res.len() != kids.len() {
                // the backend failed
                return None;
            }
            // (distinct cells give distinct child keys; a repeated cell finds its first copy)
            for (i, &c) in cands.iter().enumerate() {
                if out[i].is_none() {
                    let k = kids.iter().position(|k| k.0 as usize == c).unwrap();
                    out[i] = Some(res[k]);
                }
            }
        }
        out.into_iter().collect()
    }

    /// One line of service statistics.
    pub fn summary(&self) -> String {
        let c = &self.sh.c;
        let wall = self.sh.t0.elapsed().as_secs_f64();
        let busy = c.busy_us.load(Relaxed) as f64 / 1e6;
        let games = c.games.load(Relaxed);
        format!(
            "{}: {} requests, {} children ({} from cache), {} batches, {} positions run, {} games ({:.1} plies each), backend busy {:.1} s of {:.1} s ({:.0}%), {:.0} games/s while busy, {} timeouts, {} waits abandoned at a stop, {} errors",
            self.backend,
            c.requests.load(Relaxed),
            c.children.load(Relaxed),
            c.cached.load(Relaxed),
            c.batches.load(Relaxed),
            c.run.load(Relaxed),
            games,
            c.plies.load(Relaxed) as f64 / games.max(1) as f64,
            busy,
            wall,
            100.0 * busy / wall.max(1e-9),
            games as f64 / busy.max(1e-9),
            c.timeouts.load(Relaxed),
            c.abandoned.load(Relaxed),
            c.errors.load(Relaxed)
        )
    }
}

/// The service loop: take every waiting request (up to `max_batch` children), run the children not cached, answer.
fn serve(sh: &Shared, backend: &Backend, rx: mpsc::Receiver<Job>) {
    // batch time over windows of 64 batches that ran something, for the one warning about a slow GPU
    let (mut win_us, mut win_n, mut warned) = (0u64, 0u64, false);
    while let Ok(first) = rx.recv() {
        let mut jobs = vec![first];
        let mut n = jobs[0].kids.len();
        // (a soft cap: the last job taken may pass it by its own children)
        while n < sh.cfg.max_batch {
            match rx.try_recv() {
                Ok(j) => {
                    n += j.kids.len();
                    jobs.push(j);
                }
                Err(_) => break,
            }
        }
        // the children to run: not cached (another batch may have run them since), each once; the cached ones are
        // copied out now, since the inserts below may clear their shard
        let mut idx: HashMap<u64, usize> = HashMap::new();
        let mut hit: HashMap<u64, [u32; 3]> = HashMap::new();
        let mut run: Vec<(usize, u16, u64)> = Vec::new();
        for (ji, j) in jobs.iter().enumerate() {
            for &(c, key) in &j.kids {
                if idx.contains_key(&key) || hit.contains_key(&key) {
                    continue;
                }
                match sh.get(key) {
                    Some(r) => {
                        hit.insert(key, r);
                    }
                    None => {
                        idx.insert(key, run.len());
                        run.push((ji, c, key));
                    }
                }
            }
        }
        let t = Instant::now();
        let res = if run.is_empty() { Ok((Vec::new(), 0)) } else { play(sh, backend, &mut jobs, &run) };
        let us = t.elapsed().as_micros() as u64;
        sh.c.busy_us.fetch_add(us, Relaxed);
        sh.c.batches.fetch_add(1, Relaxed);
        match res {
            Ok((r, plies)) => {
                sh.c.run.fetch_add(run.len() as u64, Relaxed);
                sh.c.games.fetch_add((run.len() * sh.cfg.playouts.max(1)) as u64, Relaxed);
                sh.c.plies.fetch_add(plies, Relaxed);
                for (k, &(_, _, key)) in run.iter().enumerate() {
                    let mut m = sh.shard(key).lock().unwrap_or_else(|e| e.into_inner());
                    // bounded: 2^16 entries per shard, about 3 MB each and 50 MB over the 16 shards (a cleared
                    // result is recomputed exactly when it is asked for again)
                    if m.len() >= 1 << 16 {
                        m.clear();
                    }
                    m.insert(key, r[k]);
                }
                for j in jobs.iter_mut() {
                    let v: Vec<[u32; 3]> = j.kids.iter().map(|&(_, key)| idx.get(&key).map_or_else(|| hit[&key], |&k| r[k])).collect();
                    j.answer(v);
                }
            }
            Err(e) => {
                if sh.c.errors.fetch_add(1, Relaxed) == 0 {
                    eprintln!("rank service: {e}");
                }
                for j in jobs.iter_mut() {
                    j.answer(Vec::new());
                }
            }
        }
        if !run.is_empty() {
            win_us += us;
            win_n += 1;
            if win_n == 64 {
                if !warned && win_us / win_n > SLOW_BATCH_US {
                    warned = true;
                    eprintln!(
                        "rank service: warning: the last 64 batches took {:.0} ms each on average (usually about 10): another process may be using the GPU, and every ordered node waits that long (--gpu-wait-ms caps it)",
                        win_us as f64 / win_n as f64 / 1e3
                    );
                }
                win_us = 0;
                win_n = 0;
            }
        }
    }
}

fn child_seed(sh: &Shared, key: u64) -> u64 {
    mix64(key ^ sh.cfg.seed) | 1
}

/// Runs the playouts of `run` (job, cell, child key): results per entry and the plies played.
fn play(sh: &Shared, backend: &Backend, jobs: &mut [Job], run: &[(usize, u16, u64)]) -> Result<(Vec<[u32; 3]>, u64), String> {
    let cfg = &sh.cfg;
    match backend {
        #[cfg(all(feature = "gpu", not(target_arch = "wasm32")))]
        Backend::Gpu(g) => {
            let mut lists = Vec::with_capacity(run.len());
            let mut seeds = Vec::with_capacity(run.len());
            for &(ji, c, key) in run {
                let p = &mut jobs[ji].parent;
                p.make(c as usize);
                lists.push(crate::gpu::encode_position(p));
                p.undo();
                seeds.push(child_seed(sh, key));
            }
            g.rollouts_seeded(&lists, cfg.playouts.max(1), &seeds, cfg.sharp, cfg.max_plies, cfg.tournament)
        }
        Backend::Cpu => {
            let kids: Vec<(Position, u64)> = run
                .iter()
                .map(|&(ji, c, key)| {
                    let mut p = (*jobs[ji].parent).clone();
                    p.make(c as usize);
                    (p, child_seed(sh, key))
                })
                .collect();
            let threads = cfg.cpu_threads.max(1).min(kids.len());
            let next = std::sync::atomic::AtomicUsize::new(0);
            let out: Mutex<Vec<([u32; 3], u64)>> = Mutex::new(vec![([0; 3], 0); kids.len()]);
            std::thread::scope(|s| {
                for _ in 0..threads {
                    s.spawn(|| {
                        loop {
                            let i = next.fetch_add(1, Relaxed);
                            if i >= kids.len() {
                                break;
                            }
                            // (`rollout` takes its moves back, so the CPU backend does not count plies)
                            let (mut p, seed) = (kids[i].0.clone(), kids[i].1);
                            let mut rng = crate::play::Rng(seed);
                            let mut w = [0u32; 3];
                            for _ in 0..cfg.playouts.max(1) {
                                w[crate::rollout::rollout(&mut p, &mut rng, cfg.max_plies.max(1) as usize, cfg.sharp as f64) as usize] += 1;
                            }
                            out.lock().unwrap()[i] = (w, 0);
                        }
                    });
                }
            });
            let v = out.into_inner().unwrap();
            let plies = v.iter().map(|x| x.1).sum();
            Ok((v.into_iter().map(|x| x.0).collect(), plies))
        }
    }
}

/// df-pn's side of the service (a field of `Dfpn`): which attacker nodes ask, how long they wait, how the answer
/// reorders, and what it changed.
#[derive(Clone, Debug)]
pub struct RankHook {
    pub ranker: Arc<Ranker>,
    /// attacker nodes fewer than this many plies below the search root ask
    pub plies: usize,
    pub wait: Duration,
    /// 0: sort the candidates by the attacker's playout score (ties: static order); 1: by the sum of the static
    /// and the playout ranks (ties: static order); 2: sort the first `split` and the rest separately (the cells
    /// df-pn checks for a hidden threat, its first `hidden_cands`, stay the static ones); with `split` 0 (df-pn's
    /// `hidden_cands` 0: every candidate gets the check) or not below the number of candidates, the same as 0
    pub mode: u8,
    pub split: usize,
    pub stats: HookStats,
}

#[derive(Clone, Debug, Default)]
pub struct HookStats {
    /// attacker nodes that asked, that got no answer in time, whose first `width` candidates changed, and the
    /// candidates that entered the first `width` by it
    pub asked: u64,
    pub unanswered: u64,
    pub changed: u64,
    pub entered: u64,
    /// time this search spent waiting for answers, microseconds
    pub wait_us: u64,
}

impl HookStats {
    pub fn add(&mut self, o: &HookStats) {
        self.asked += o.asked;
        self.unanswered += o.unanswered;
        self.changed += o.changed;
        self.entered += o.entered;
        self.wait_us += o.wait_us;
    }
}

impl RankHook {
    pub fn new(ranker: Arc<Ranker>, plies: usize, wait: Duration, mode: u8) -> RankHook {
        RankHook { ranker, plies, wait, mode, split: 0, stats: HookStats::default() }
    }

    /// Reorders the attacker's candidates `cands` ((cell, static score), best first) at `pos` (attacker to
    /// move) by playouts. `width`: how many the caller keeps (for the statistics). `stop`, `deadline`: the
    /// search's own; the wait ends when either is reached (the candidates then keep the static order).
    pub fn reorder(&mut self, pos: &mut Position, cands: &mut [(usize, f64)], width: usize, stop: Option<&AtomicBool>, deadline: Option<Instant>) {
        if cands.len() < 2 {
            return;
        }
        self.stats.asked += 1;
        let cells: Vec<usize> = cands.iter().map(|x| x.0).collect();
        let t = Instant::now();
        let res = self.ranker.rank_until(pos, &cells, self.wait, stop, deadline);
        self.stats.wait_us += t.elapsed().as_micros() as u64;
        let Some(res) = res else {
            self.stats.unanswered += 1;
            return;
        };
        let me = pos.to_move as usize;
        let score = |w: &[u32; 3]| -> u64 {
            // the attacker's score in half games, exact (no floating point: the order must not depend on rounding)
            2 * w[me] as u64 + w[0] as u64
        };
        let sc: Vec<u64> = res.iter().map(score).collect();
        let mut order: Vec<usize> = (0..cands.len()).collect();
        if self.mode == 1 {
            // playout rank: 0 for the best
            let mut by: Vec<usize> = (0..cands.len()).collect();
            by.sort_by(|&a, &b| sc[b].cmp(&sc[a]));
            let mut prank = vec![0usize; cands.len()];
            for (r, &i) in by.iter().enumerate() {
                prank[i] = r;
            }
            order.sort_by_key(|&i| i + prank[i]);
        } else if self.mode == 2 && self.split > 0 && self.split < cands.len() {
            let s = self.split;
            order[..s].sort_by(|&a, &b| sc[b].cmp(&sc[a]));
            order[s..].sort_by(|&a, &b| sc[b].cmp(&sc[a]));
        } else {
            order.sort_by(|&a, &b| sc[b].cmp(&sc[a]));
        }
        let w = width.min(cands.len());
        let entered = order[..w].iter().filter(|&&i| i >= w).count() as u64;
        if entered > 0 {
            self.stats.changed += 1;
            self.stats.entered += entered;
        }
        let old: Vec<(usize, f64)> = cands.to_vec();
        for (k, &i) in order.iter().enumerate() {
            cands[k] = old[i];
        }
    }
}
