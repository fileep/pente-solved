//! Proof-number search for "the attacker wins", following Allis' gomoku solution, extended for captures.
//!
//! * Attacker (OR) nodes: a win in one or a VCF proves the node. Otherwise the candidates are the best moves by
//!   ordering, those that leave a winning threat after a defender pass ("hidden threats", Allis) first. A
//!   restricted move list costs completeness, never soundness.
//! * Defender (AND) nodes: a defender win in one or a defender VCF disproves the node. Against a five threat the
//!   defender's moves are the blocks and captures. Otherwise the defender passes: if the attacker then wins by
//!   VCF, the defender's moves are the cells that proof depended on plus every global counter (own fours,
//!   captures, capture threats). That is the sound "strict" mode. In "threat" mode a VCT win after the pass is
//!   used the same way (Allis' heuristic white-move selection, checked by the tests against full-width replies).
//!   With no threat at all, every legal move (one per symmetry class) must be refuted.
//!
//! Proven positions are cached by canonical key and shared by all searches.

use crate::board::*;
use crate::eval::move_score;
use crate::threat::{Vcf, Vct, flip_side, global_counters};
use std::collections::HashMap;
use std::sync::Mutex;

pub const INF: u32 = u32::MAX / 4;

#[derive(Clone, Copy)]
struct PNode {
    parent: u32,
    first: u32,
    nch: u16,
    mv: u16,
    pn: u32,
    dn: u32,
    depth: u16,
    expanded: bool,
    /// defender nodes without any attacker threat: 0 plain, 1 only the pass child so far, 2 the pass child is
    /// decided and the node waits to be expanded full width (its pass proof kept as the template, see `pass_of`)
    stage: u8,
}

/// The "move" of a pass child: the defender does nothing (a proof device only; see `simulate`).
pub const PASS: u16 = u16::MAX - 1;

fn play(pos: &mut Position, m: u16) {
    if m == PASS { flip_side(pos) } else { pos.make(m as usize) }
}


#[derive(Clone, Debug)]
pub struct ProveOpts {
    pub max_nodes: usize,
    pub attacker_width: usize,
    /// use VCT (threat-space) wins after a pass to narrow the defender's moves; false: VCF only (strict proof)
    pub threat_mode: bool,
    pub max_depth: u16,
    pub vcf_depth: i32,
    pub vct_depth: i32,
    pub probe_nodes: u64,
    /// try a proven sibling's proof before expanding an attacker node
    pub simulate: bool,
    pub sim_budget: i64,
    /// at defender nodes with no attacker threat, prove the defender's pass first and replay that proof against
    /// every real reply
    pub pass_proofs: bool,
    /// proof number added to a defender node waiting on its pass proof: the replies the pass proof will not cover
    pub pass_cost: u32,
    /// the attacker's moves at the root, best first (for example ranked by GPU playouts); empty: by move ordering
    pub root_moves: Vec<u16>,
    /// print a progress line every this many expansions (0: never)
    pub progress: usize,
    /// df-pn: attacker nodes fewer than this many plies below the root rank their candidates by a short
    /// alpha-beta search (`engine_nodes` each) instead of the move-ordering score
    pub engine_plies: usize,
    pub engine_nodes: u64,
    /// df-pn: candidates checked for a hidden threat (a win after a defender pass), and that check's node limit
    pub hidden_cands: usize,
    pub hidden_nodes: u64,
    /// df-pn: the defender's continuous-four test at its own nodes gets probe_nodes / this
    pub def_vcf_div: u64,
    /// df-pn: initial proof and disproof numbers of new positions from the static evaluation (0: off), the
    /// largest initial number
    pub eval_init: u32,
    /// df-pn: progressive widening step at attacker nodes (0: all attacker_width moves at once)
    pub widen_step: usize,
    /// df-pn replay: other proven template replies to try when a reply's own counterpart is missing
    pub sim_siblings: usize,
    /// df-pn replay (`--sim-own-child`): a defender reply whose template counterpart is not playable is taken as
    /// covered when the table holds a proof of the target's own child (the same check `simulate` makes at every
    /// target node); docs/lab/e7-replay-diagnosis.md fix 4
    pub own_child: bool,
    /// proof tree (`--replay-repair N`): repairs (bounded df-pn of the exact position, `Dfpn::repair`) inside the
    /// tree's plain replays (pass-proof replays of the reply stage, sibling replays and pushes), N MID calls each
    /// (0: none); docs/lab/e7-replay-diagnosis.md fix 5
    pub replay_repair: u64,
    /// replays with repairs (`--replay-repair-or`): an attacker node whose child walk fails is repaired itself
    /// (bounded df-pn of the exact position, so Player 1 may win another way), instead of failing the replay
    pub replay_repair_or: bool,
    /// df-pn 1+epsilon: epsilon = 1 / eps_div
    pub eps_div: u32,
    /// no relevance zones: quiet defender nodes get every legal move even when the attacker wins by continuous
    /// fours after a pass (an independent check of zone-based proofs; far more expensive)
    pub no_zone: bool,
    /// df-pn attacker moves, "must defend": when the defender would win by continuous fours if the attacker
    /// passed, only the cells that win depended on and the attacker's global counters (fours, captures, capture
    /// threats) are candidates (restricting attacker moves only loses proofs, never makes one unsound)
    pub must_defend: bool,
    /// node limit of that probe for the defender's continuous fours (0: probe_nodes)
    pub must_defend_nodes: u64,
    /// df-pn attacker moves kept even when outside the width (appended after the ranked moves), a bit set: 1
    /// captures, 2 moves saving a pair the defender could capture next, 4 the pass template's best move (read
    /// from the shared table, so the list then depends on what other searches have proven). Off by default:
    /// none of them added proofs on both quiet sets (docs/solving-strategies.md)
    pub keep_tactical: u8,
    /// the threat solvers count capture threats as forcing when the attacker is one capture from a capture win
    /// (`Vcf::capture_threats`), in every continuous-four test, zone and VCT of the search
    pub capture_threats: bool,
    /// with `capture_threats`: captures count as forcing at any capture count (when they open a four), not only
    /// from three captures (`Vcf::capture_opens`)
    pub capture_opens: bool,
    /// VCT (threat mode): threat moves tried per attacker node (`Vct::max_threats`, 0: all)
    pub vct_threats: usize,
    /// df-pn replays: prove a position from a template's proof without walking it when the two differ only by
    /// defender stones the proof cannot see (the transfer lemma, dfpn/zone.rs): 0 off, 1 the strict condition,
    /// 2 the lemma's conditions. A proof whose zone walk meets a capture-threat VCF or a node forced by a capture
    /// win gives no zone (the lemma is proven for fours-only VCF trees)
    pub zone_transfer: u8,
    /// steps (MID calls) for reading one proof's zone back from the table
    pub zone_budget: i64,
    /// df-pn replays take `LOADED` proofs (reloaded from a partial or format 2 file, so their trees may have
    /// holes) as templates: their best moves are only hints, every step is still re-checked in the replayed
    /// position, so a hole or a wrong hint only makes the replay fail. Off whenever `zone_transfer` is on (a
    /// transfer reads the template's tree, which a `LOADED` proof does not have). On in `dfpn-tree` jobs
    /// (`TreeOpts::default`), off elsewhere
    pub loaded_hints: bool,
    /// df-pn wide-node bookkeeping in `mid()` (docs/lab/widenode.md), a bit set, 0 (the default) off: 1 re-read a
    /// rotating slice of open children per turn (and the child about to be searched) instead of all of them; 2 an
    /// attacker move the table proves proves its node even outside the active widening slice; 4 set up the replies
    /// of a wide defender node lazily, in chunks, after its pass stage, the rest priced as one remainder child; 8
    /// a per-search cache of wide defender nodes' child keys and proven children (no make, no probe for those
    /// on re-entry); 16 set up children with light makes (`Position::make_light`); 32 set up a wide defender
    /// node's replies only after its pass stage (all at once); 64 re-read an open child only when a proof or
    /// disproof was stored in its key's bucket since it was read (exact; overrides 1); 128 with 4, price each reply
    /// not set up yet at 1 instead of the mean proof number of the open replies set up
    pub wide_node: u8,
    /// df-pn Gomoku mode (gomoku.rs), a bit set, 0 off: 1 a threat-space search (fours and threes, Allis'
    /// dependency-based search) at attacker nodes where no capture can take part, a win proving the node; 2 its
    /// relevance zone as the defender's list at quiet defender nodes (no continuous-four win after a pass); 4 local
    /// mode for bit 1: defender captures are allowed when they cannot touch the line (`gomoku::Tss::local`). Proofs
    /// that use it are marked uncertified (`dfpn::PROOFS_GOMOKU`). Not under `no_zone`
    pub gomoku: u8,
    /// Gomoku mode: node limit and depth (threats) of each threat-space search
    pub gomoku_nodes: u64,
    pub gomoku_depth: i32,
    /// relevance zones at quiet defender nodes (RZS; dfpn/zone.rs, "Quiet nodes"), an exploration mode, off (0) by
    /// default: a zone walk that meets a quiet full-width defender node takes the zone of that node's pass proof,
    /// plus the zones of the replies the pass proof's zone can see; the replies it cannot see add nothing. At most
    /// one such quiet layer on any line of a proof, and a proof with one transfers only stones alone in their
    /// five-cell windows. Needs `zone_transfer` to act; its proofs are uncertified like every transfer
    pub rzs: u8,
    /// census only (no change to the search): at every pass stage, walk the pass proof's zone (with `rzs`'s rule)
    /// and count the open replies it would cover and the replay work spent on them (`DfpnStats::rzs_*`); the walks'
    /// steps are not counted as MID calls
    pub rzs_census: bool,
    /// census only, with `rzs_census`: a "what if" walk that does not stop where RZS would give no zone. A node
    /// that needs capture threats or captures (no zone today) takes the cells its win plays, and any number of
    /// quiet layers is accepted; the zone records both (`Zone::ct`, `Zone::q`). Estimates what RZS would cover
    /// once capture-threat zones exist; such zones are never used for a transfer
    pub rzs_survey: bool,
    /// df-pn threat-space pre-check at attacker nodes (tss.rs), a bit set: 1 prove a found threat line at once by a
    /// df-pn sub-search whose attacker moves are the threat-space search's winning first moves (`tss_verify` MID
    /// calls, counted as the search's own; sound: its defender lists are df-pn's), 2 put the line's first move first
    /// in the attacker's list when it is not proven so, 4 gated: search only from the moves df-pn's list found to
    /// threaten continuous fours (no search when there are none), 8 fours and captures below the threat search's
    /// root must depend on the last threat moves too. 0: off (the default)
    pub tss: u8,
    /// threat-space search: node limit per call, most attacker moves, threat moves per attacker node, nested
    /// defender counter-fours, winning first moves collected at the sub-search's attacker nodes
    pub tss_nodes: u64,
    pub tss_depth: i32,
    pub tss_width: usize,
    pub tss_counter: u8,
    pub tss_first: usize,
    /// MID calls of one pre-check's sub-search
    pub tss_verify: u64,
    /// df-pn replays started by `Dfpn::replay` (the proof tree's reply stage, re-replays and sibling replays,
    /// `dfpn --replay-from`): node limit of the continuous-four searches inside them (attacker leaves re-solved,
    /// defender zones after a pass); 0: `probe_nodes`. The searches' node counts depend on what the solver met
    /// before (its failure table), so a stone far away can push the win the template found past `probe_nodes`
    /// (docs/state-reduction.md, strategy 2: the corner reply A19). A larger limit finds such wins again. It adds
    /// no rule: a win it finds is an ordinary continuous-four win, and a zone it gives is the zone rule every job
    /// uses. Off by default
    pub replay_probe: u64,
    /// the same for df-pn's own pass-stage replays (inside a search: quiet defender nodes replaying their pass
    /// proof); 0: `probe_nodes`. Off by default
    pub pass_replay_probe: u64,
    /// replays started by `Dfpn::replay` store their steps' proofs without evicting other positions' proofs
    /// (`Table::put_soft`); the replayed position's own proof is stored as usual. Their cheap proofs otherwise
    /// evict the cheap proofs of the template itself (4-slot buckets), and a template entry lost fails every later
    /// replay through it: at K10 J11 H10, the reply stage's replays proved 91 far replies in a row with a 1.5 GB
    /// table, then none (16 with 0.75 GB; each replay alone proves them). Off by default
    pub replay_soft: bool,
    /// proof tree jobs (the reply stage's mini-jobs, leaf jobs at OR nodes reached by a defender reply): at every
    /// attacker node of the job, the best move of the same position without the reply's stone (the AND node's
    /// pass proof, read from the table) is tried first (docs/state-reduction.md, strategy 3(a)). It only orders
    /// the attacker's moves. Off by default
    pub stone_hint: bool,
    /// mirror and shift twins (docs/state-reduction.md, strategy 1; twin.rs): the proof tree tries to prove an
    /// open leaf (OR or AND) and each open reply of its reply stage by replaying a proven twin through the cell
    /// map (`Dfpn::replay_mapped`: the twin's attacker moves, every other step checked in the real position), and
    /// puts a proven twin's move first among an OR node's candidates. Off by default
    pub twin_replay: bool,
    /// the four-line hint inside mapped replays (twin.rs): only the order of the attacker's tries in a complete
    /// continuous-four search changes. On with `twin_replay` unless `--twin-no-hint`
    pub twin_hint: bool,
    /// steps per mapped replay; twins tried per position; orientations tried per twin
    pub twin_budget: i64,
    pub twin_max: usize,
    pub twin_orients: usize,
    /// repairs inside mapped replays: where the twin's proof fails at a node (its entry evicted, a leaf that is
    /// not a win here, a move or reply with no counterpart), that node is proven by a df-pn search of this many
    /// MID calls in the real position (and a quiet node's replies by its own pass proof); 0: off
    pub twin_repair: u64,
    /// the proof tree's twin sweep: every 32 results, open nodes at most this many plies below the root whose
    /// proven twin the table holds (and that were not tried with it) get a mapped replay; 0: off
    pub twin_sweep: usize,
    /// steps of a mapped replay inside an AND node's reply stage (one worker holds the node meanwhile); a reply it
    /// does not prove becomes an explicit child, whose leaf evaluation replays with `twin_budget`
    pub twin_reply_budget: i64,
    /// B14 (off: 0): at a zone node (the attacker wins by continuous fours after a defender pass), up to this many
    /// more continuous-four searches after the pass, each with the attacker's forcing moves kept off the cells
    /// of the current zone intersection and of the lines found so far; the defender's list is the intersection
    /// of the lines' zones plus the global counters (a move outside it leaves one of the lines intact). Empty:
    /// the node is proven at once. Not with VCT zones (`threat_mode`) or `no_zone`
    pub b14: u8,
    /// node budget of each B14 search (0: `probe_nodes`)
    pub b14_nodes: u64,
}
impl Default for ProveOpts {
    fn default() -> Self {
        ProveOpts { max_nodes: 2_000_000, attacker_width: 10, threat_mode: false, max_depth: 40, vcf_depth: 10, vct_depth: 3, probe_nodes: 20_000, simulate: true, sim_budget: 20_000, pass_proofs: true, pass_cost: 150, root_moves: Vec::new(), progress: 0, engine_plies: 0, engine_nodes: 8000, hidden_cands: 0, hidden_nodes: 3000, def_vcf_div: 1, eval_init: 0, widen_step: 0, sim_siblings: 0, own_child: false, replay_repair: 0, replay_repair_or: false, eps_div: 4, must_defend: true, must_defend_nodes: 0, keep_tactical: 0, no_zone: false, capture_threats: crate::threat::CAPTURE_THREATS, capture_opens: crate::threat::CAPTURE_OPENS, vct_threats: crate::threat::VCT_THREATS, zone_transfer: 0, zone_budget: 20_000, loaded_hints: false, wide_node: 0, gomoku: 0, gomoku_nodes: 2000, gomoku_depth: 8, rzs: 0, rzs_census: false, rzs_survey: false, tss: 0, tss_nodes: 2000, tss_depth: 8, tss_width: 12, tss_counter: 2, tss_first: 2, tss_verify: 2000, replay_probe: 0, pass_replay_probe: 0, replay_soft: false, stone_hint: false, twin_replay: false, twin_hint: true, twin_budget: 10_000_000, twin_max: 4, twin_orients: 1, twin_repair: 10_000, twin_sweep: 1, twin_reply_budget: 100_000, b14: 0, b14_nodes: 0 }
    }
}

#[derive(Default, Debug, Clone)]
pub struct ProveStats {
    pub nodes: usize,
    pub expansions: usize,
    pub full_width: usize,
    pub zone_nodes: usize,
    pub forced_nodes: usize,
    pub cache_hits: usize,
    pub sim_tries: usize,
    pub sim_hits: usize,
    pub pass_nodes: usize,
    pub pass_proven: usize,
    pub sim_fail_leaf: usize,
    pub sim_new_reply: usize,
    /// simulation failures: budget, a defender win or depth limit, a reply none of the tried proofs refutes, a
    /// reply with nothing to try, attacker move unavailable
    pub sim_fail: [usize; 5],
}

/// Shared cache: canonical key -> true (attacker to move or not, recorded as "the side named wins").
pub type Cache = Mutex<HashMap<u64, u8>>;

pub struct Prover<'a> {
    nodes: Vec<PNode>,
    root: Position,
    attacker: u8,
    pub o: ProveOpts,
    pub stats: ProveStats,
    cache: &'a Cache,
    /// how often a move proved an attacker node, by cell and depth: tried first at new attacker nodes, so a
    /// defender reply that changes nothing is refuted by the move that refuted its siblings
    win_hist: Vec<u32>,
    /// solvers kept across expansions, so their failure tables carry over between related positions
    vcf: Vcf,
    hid: Vcf,
    vct: Vct,
    /// defender node -> its pass child (the template proof for its real replies)
    pass_of: HashMap<u32, u32>,
    last_full: bool,
    t0: std::time::Instant,
}

impl<'a> Prover<'a> {
    pub fn new(root: Position, o: ProveOpts, cache: &'a Cache) -> Prover<'a> {
        let attacker = root.to_move;
        Prover::with_attacker(root, attacker, o, cache)
    }
    /// The attacker may be the side not to move (proving a defender node such as "after K10, P1 wins").
    pub fn with_attacker(root: Position, attacker: u8, o: ProveOpts, cache: &'a Cache) -> Prover<'a> {
        let (ct, co, vt) = (o.capture_threats, o.capture_opens, o.vct_threats);
        let mut p = Prover {
            nodes: Vec::with_capacity(1 << 16),
            root,
            attacker,
            o,
            stats: ProveStats::default(),
            cache,
            win_hist: vec![0; SIZE * 64],
            vcf: Vcf::with_bits(20_000, 20).with_capture_threats(ct).with_capture_opens(co),
            hid: Vcf::with_bits(3000, 18).with_capture_threats(ct).with_capture_opens(co),
            vct: {
                let mut v = Vct::with_bits(20_000, 18).with_options(ct, vt);
                v.capture_opens = co;
                v
            },
            pass_of: HashMap::new(),
            last_full: false,
            t0: std::time::Instant::now(),
        };
        p.nodes.push(PNode { parent: u32::MAX, first: 0, nch: 0, mv: u16::MAX, pn: 1, dn: 1, depth: 0, expanded: false, stage: 0 });
        p
    }

    fn pos_of(&self, mut i: u32) -> Position {
        let mut path = Vec::new();
        while i != 0 {
            path.push(self.nodes[i as usize].mv);
            i = self.nodes[i as usize].parent;
        }
        let mut p = self.root.clone();
        for &m in path.iter().rev() {
            play(&mut p, m);
        }
        p
    }

    fn cached(&self, key: u64) -> Option<u8> {
        self.cache.lock().unwrap().get(&key).copied()
    }
    fn store(&self, key: u64, winner: u8) {
        self.cache.lock().unwrap().insert(key, winner);
    }

    /// Runs until the root is decided or the node budget is spent. Some(true): attacker wins (proof), Some(false):
    /// the defender wins (a VCF or win found for it everywhere), None: unknown.
    pub fn run(&mut self) -> Option<bool> {
        while self.nodes[0].pn != 0 && self.nodes[0].dn != 0 && self.nodes.len() < self.o.max_nodes {
            // most-proving node
            let mut i = 0u32;
            let mut pos = self.root.clone();
            while self.nodes[i as usize].expanded {
                let n = self.nodes[i as usize];
                let or = pos.to_move == self.attacker;
                let mut best = u32::MAX;
                let mut bv = u32::MAX;
                for k in 0..n.nch as u32 {
                    let c = &self.nodes[(n.first + k) as usize];
                    let v = if or { c.pn } else { c.dn };
                    if v < bv {
                        bv = v;
                        best = n.first + k;
                    }
                }
                if best == u32::MAX {
                    break;
                }
                i = best;
                play(&mut pos, self.nodes[i as usize].mv);
            }
            self.expand(i, &mut pos);
            if self.o.progress > 0 && self.stats.expansions % self.o.progress == 0 {
                let r = &self.nodes[0];
                eprintln!(
                    "{:.0} s: {} expansions, {} nodes, root pn {} dn {}; pass {}/{} proven, simulation {}/{}",
                    self.t0.elapsed().as_secs_f64(),
                    self.stats.expansions,
                    self.nodes.len(),
                    r.pn,
                    r.dn,
                    self.stats.pass_proven,
                    self.stats.pass_nodes,
                    self.stats.sim_hits,
                    self.stats.sim_tries
                );
            }
            // update ancestors
            let mut j = i;
            loop {
                self.update(j);
                if j == 0 {
                    break;
                }
                j = self.nodes[j as usize].parent;
            }
        }
        let r = &self.nodes[0];
        if r.pn == 0 {
            Some(true)
        } else if r.dn == 0 {
            Some(false)
        } else {
            None
        }
    }

    fn update(&mut self, i: u32) {
        let n = self.nodes[i as usize];
        if !n.expanded || n.nch == 0 {
            return;
        }
        if n.stage == 1 {
            // only the pass child: its numbers are the node's, until it is decided; then the node is expanded
            // full width, the pass proof (if any) kept for simulation
            let c = self.nodes[n.first as usize];
            let pc = self.o.pass_cost;
            let nn = &mut self.nodes[i as usize];
            if c.pn == 0 || c.dn == 0 {
                if c.pn == 0 {
                    self.stats.pass_proven += 1;
                } else {
                    self.pass_of.remove(&i);
                }
                nn.stage = 2;
                nn.expanded = false;
                nn.pn = pc;
                nn.dn = 1;
            } else {
                nn.pn = c.pn.saturating_add(pc).min(INF);
                nn.dn = c.dn;
            }
            return;
        }
        let or = (self.root.to_move == self.attacker) == (n.depth % 2 == 0);
        let (mut pn, mut dn) = if or { (INF, 0u32) } else { (0u32, INF) };
        for k in 0..n.nch as u32 {
            let c = &self.nodes[(n.first + k) as usize];
            if or {
                pn = pn.min(c.pn);
                dn = dn.saturating_add(c.dn).min(INF);
            } else {
                pn = pn.saturating_add(c.pn).min(INF);
                dn = dn.min(c.dn);
            }
        }
        let nn = &mut self.nodes[i as usize];
        nn.pn = pn;
        nn.dn = dn;
        if pn == 0 && i != 0 {
            let key = self.pos_of(i).canon_key();
            self.store(key, self.attacker);
        }
        if pn == 0 && or {
            if let Some(c) = (0..n.nch as u32).map(|k| n.first + k).find(|&c| self.nodes[c as usize].pn == 0) {
                let cell = self.nodes[c as usize].mv as usize;
                self.win_hist[(n.depth as usize).min(63) * SIZE + cell] += 1;
            }
        }
    }

    fn set(&mut self, i: u32, proven: bool) {
        let n = &mut self.nodes[i as usize];
        n.expanded = true;
        n.nch = 0;
        if proven {
            n.pn = 0;
            n.dn = INF;
        } else {
            n.pn = INF;
            n.dn = 0;
        }
    }

    /// Terminal tests shared by expansion and simulation: Some(true) the attacker wins here, Some(false) the
    /// defender does (or the depth limit is reached), None: the position needs children.
    fn terminal(&mut self, pos: &mut Position, depth: u16) -> Option<bool> {
        let att = self.attacker;
        let me = pos.to_move;
        let or = me == att;
        if pos.winner != 0 {
            return Some(pos.winner == att);
        }
        let key = pos.canon_key();
        if let Some(w) = self.cached(key) {
            self.stats.cache_hits += 1;
            return Some(w == att);
        }
        if pos.winning_move(me).is_some() {
            return Some(or);
        }
        self.vcf.limit = self.o.probe_nodes;
        if self.vcf.solve(pos, self.o.vcf_depth).is_some() {
            // the side to move wins by continuous fours: a proof either way
            self.store(key, me);
            return Some(or);
        }
        if depth >= self.o.max_depth {
            return Some(false);
        }
        None
    }

    /// The moves of a non-terminal node, with initial proof-number weights.
    fn gen_moves(&mut self, pos: &mut Position, depth: u16) -> Vec<(u16, u32)> {
        let att = self.attacker;
        let me = pos.to_move;
        let or = me == att;
        let t = tables();
        let stab = pos.stabilizer();
        self.last_full = false;
        let mut moves: Vec<(u16, u32)> = Vec::new(); // move, initial proof-ish number
        let push_unique = |moves: &mut Vec<(u16, u32)>, c: usize, w: u32| {
            if stab.len() == 1 {
                if !moves.iter().any(|&(m, _)| m as usize == c) {
                    moves.push((c as u16, w));
                }
                return;
            }
            let rep = stab.iter().map(|&s| t.sym[s][c]).min().unwrap();
            if !moves.iter().any(|&(m, _)| stab.iter().map(|&s| t.sym[s][m as usize]).min().unwrap() == rep) {
                moves.push((c as u16, w));
            }
        };
        let opp = 3 - me;
        if pos.n4(opp) > 0 {
            self.stats.forced_nodes += 1;
            let mut v = Vec::new();
            pos.five_cells(opp, &mut v);
            pos.capture_moves(me, &mut v);
            for c in v {
                if pos.is_legal(c as usize) {
                    push_unique(&mut moves, c as usize, 1);
                }
            }
        } else if or && depth == 0 && !self.o.root_moves.is_empty() {
            let rm = self.o.root_moves.clone();
            for (rank, &c) in rm.iter().take(self.o.attacker_width).enumerate() {
                if pos.is_legal(c as usize) {
                    push_unique(&mut moves, c as usize, 1 + rank as u32 / 3);
                }
            }
        } else if or {
            // best moves by ordering; hidden threats (win after a defender pass) first and cheaper
            let mut cands: Vec<(usize, f64)> = Vec::new();
            for &c in &t.onboard {
                let c = c as usize;
                let restrict = pos.move_count == 2 && pos.tournament;
                let near = if restrict { pos.near[2][c] } else { pos.near[1][c] };
                if !pos.is_legal(c) || (near == 0 && pos.move_count > 1) {
                    continue;
                }
                cands.push((c, move_score(pos, c, me)));
            }
            cands.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
            cands.truncate(self.o.attacker_width * 2);
            let mut scored: Vec<(usize, u32)> = Vec::new();
            for (rank, &(c, _)) in cands.iter().enumerate() {
                pos.make(c);
                let hidden = if pos.winner != 0 {
                    // the move itself wins (five, or a fifth capture)
                    true
                } else {
                    flip_side(pos);
                    self.hid.limit = 3000;
                    let h = self.hid.solve(pos, 8).is_some();
                    flip_side(pos);
                    h
                };
                pos.undo();
                scored.push((c, if hidden { 1 } else { 2 + rank as u32 / 3 }));
            }
            // moves that already won at this depth elsewhere come first, with the lowest proof number
            let wh = &self.win_hist[(depth as usize).min(63) * SIZE..(depth as usize).min(63) * SIZE + SIZE];
            let mut extra: Vec<usize> = (0..SIZE).filter(|&c| wh[c] > 0 && pos.is_legal(c)).collect();
            extra.sort_by_key(|&c| std::cmp::Reverse(wh[c]));
            for &c in extra.iter().take(3) {
                if let Some(e) = scored.iter_mut().find(|x| x.0 == c) {
                    e.1 = e.1.min(1);
                } else {
                    scored.push((c, 1));
                }
            }
            scored.sort_by_key(|x| x.1);
            for (c, w) in scored.into_iter().take(self.o.attacker_width) {
                push_unique(&mut moves, c, w);
            }
        } else {
            // defender: what does the attacker threaten after a pass?
            flip_side(pos);
            self.vcf.limit = self.o.probe_nodes;
            let mut zone: Option<Vec<u16>> =
                if self.o.no_zone { None } else { self.vcf.solve_zone(pos, self.o.vcf_depth).map(|_| self.vcf.zone().clone()) };
            if zone.is_none() && self.o.threat_mode && !self.o.no_zone {
                self.vct.limit = self.o.probe_nodes;
                if let Some(z) = self.vct.solve_zone(pos, self.o.vct_depth) {
                    zone = Some(z);
                }
            }
            flip_side(pos);
            match zone {
                Some(mut z) => {
                    self.stats.zone_nodes += 1;
                    global_counters(pos, me, &mut z);
                    z.sort_unstable();
                    z.dedup();
                    for c in z {
                        if pos.board[c as usize] == EMPTY && pos.is_legal(c as usize) {
                            push_unique(&mut moves, c as usize, 1);
                        }
                    }
                }
                None => {
                    self.last_full = true;
                    self.stats.full_width += 1;
                    for &c in &t.onboard {
                        if pos.is_legal(c as usize) {
                            push_unique(&mut moves, c as usize, 1);
                        }
                    }
                }
            }
        }
        moves
    }

    /// Replays the proof below node `n` (proven, built for another position) in `pos`, re-checking every node
    /// with the same tests and move lists as the search: the attacker plays the move that worked there, and every
    /// defender move generated here must have a proven counterpart there. Sound wherever the search is (the
    /// "simulation" of Kawano's tsume-shogi solver): a reply far from the action is usually refuted by its
    /// sibling's proof.
    fn simulate(&mut self, pos: &mut Position, n: u32, depth: u16, budget: &mut i64) -> bool {
        *budget -= 1;
        if *budget < 0 {
            self.stats.sim_fail[0] += 1;
            return false;
        }
        // cheap tests everywhere; the continuous-four search only where the proof there ended (a leaf). Inside
        // the proof the attacker's move is replayed, and a defender node's move list (which holds the defender's
        // fours and captures) is enough for soundness, so its own threat search is not needed
        let nd = self.nodes[n as usize];
        let quick = if pos.winner != 0 {
            Some(pos.winner == self.attacker)
        } else if let Some(w) = self.cached(pos.canon_key()) {
            Some(w == self.attacker)
        } else if pos.winning_move(pos.to_move).is_some() {
            Some(pos.to_move == self.attacker)
        } else if depth >= self.o.max_depth {
            Some(false)
        } else if nd.nch == 0 {
            self.terminal(pos, depth)
        } else {
            None
        };
        if let Some(w) = quick {
            if !w {
                self.stats.sim_fail[1] += 1;
            }
            return w;
        }
        if nd.nch == 0 {
            if self.stats.sim_fail_leaf < 8 && std::env::var("PENTE_SIMDBG").is_ok() {
                let tp = self.pos_of(n);
                eprintln!("leaf fail: here {:?} | template {:?} pn {} expanded {} stage {}", pos.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), tp.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), nd.pn, nd.expanded, nd.stage);
            }
            self.stats.sim_fail_leaf += 1;
            return false;
        }
        let or = pos.to_move == self.attacker;
        if or {
            // every attacker move proven there, the one with a tree first
            let mut cs: Vec<u32> = (0..nd.nch as u32).map(|k| nd.first + k).filter(|&c| self.nodes[c as usize].pn == 0).collect();
            cs.sort_by_key(|&c| self.nodes[c as usize].nch == 0);
            for c in cs.into_iter().take(2) {
                let m = self.nodes[c as usize].mv as usize;
                if pos.board[m] != EMPTY || !pos.is_legal(m) {
                    self.stats.sim_fail[4] += 1;
                    continue;
                }
                pos.make(m);
                let r = self.simulate(pos, c, depth + 1, budget);
                pos.undo();
                if r {
                    return true;
                }
            }
            false
        } else {
            let ms = self.gen_moves(pos, depth);
            let tmpl = self.pass_of.get(&n).copied().filter(|&t| self.nodes[t as usize].pn == 0);
            let proven: Vec<u32> = (0..nd.nch as u32).map(|k| nd.first + k).filter(|&c| self.nodes[c as usize].pn == 0 && self.nodes[c as usize].nch > 0).collect();
            for (m, _) in ms {
                // proofs to try for this reply: its own there, the pass proof, then other replies' proofs
                let mut tries: Vec<u32> = Vec::with_capacity(5);
                if let Some(c) = (0..nd.nch as u32).map(|k| nd.first + k).find(|&c| self.nodes[c as usize].mv == m) {
                    // proven there (by its own tree, or as a leaf the terminal tests decide again here)
                    if self.nodes[c as usize].pn == 0 {
                        tries.push(c);
                    }
                } else {
                    self.stats.sim_new_reply += 1;
                }
                if let Some(t) = tmpl {
                    tries.push(t);
                }
                for &c in proven.iter().rev() {
                    if tries.len() >= 4 {
                        break;
                    }
                    if !tries.contains(&c) {
                        tries.push(c);
                    }
                }
                pos.make(m as usize);
                let mut ok = false;
                let n_tries = tries.len();
                for c in tries {
                    if self.simulate(pos, c, depth + 1, budget) {
                        ok = true;
                        break;
                    }
                    if *budget < 0 {
                        break;
                    }
                }
                pos.undo();
                if !ok {
                    self.stats.sim_fail[2 + (n_tries == 0) as usize] += 1;
                    return false;
                }
            }
            true
        }
    }

    fn expand(&mut self, i: u32, pos: &mut Position) {
        self.stats.expansions += 1;
        let att = self.attacker;
        let or = pos.to_move == att;
        let depth = self.nodes[i as usize].depth;
        if let Some(w) = self.terminal(pos, depth) {
            return self.set(i, w);
        }
        // proof reuse: an attacker node tries the proof of its parent's pass, then those of proven siblings (other
        // defender replies)
        if or && self.o.simulate && i != 0 {
            let pi = self.nodes[i as usize].parent;
            let par = self.nodes[pi as usize];
            let mut sibs: Vec<u32> = (0..par.nch as u32)
                .map(|k| par.first + k)
                .filter(|&c| c != i && self.nodes[c as usize].pn == 0 && self.nodes[c as usize].nch > 0)
                .collect();
            sibs.reverse();
            sibs.truncate(2);
            // (the pass proof was already replayed against this reply when the parent was expanded)
            for &s in sibs.iter() {
                self.stats.sim_tries += 1;
                let mut budget = self.o.sim_budget;
                if self.simulate(pos, s, depth, &mut budget) {
                    self.stats.sim_hits += 1;
                    let key = pos.canon_key();
                    self.store(key, att);
                    return self.set(i, true);
                }
            }
        }
        let moves = self.gen_moves(pos, depth);
        if !or && self.last_full && self.o.pass_proofs && self.nodes[i as usize].stage == 0 && self.nodes[i as usize].mv != PASS {
            // no attacker threat: first prove the win as if the defender passed
            self.stats.pass_nodes += 1;
            let first = self.nodes.len() as u32;
            self.nodes.push(PNode { parent: i, first: 0, nch: 0, mv: PASS, pn: 1, dn: 1, depth: depth + 1, expanded: false, stage: 0 });
            self.pass_of.insert(i, first);
            let n = &mut self.nodes[i as usize];
            n.first = first;
            n.nch = 1;
            n.expanded = true;
            n.stage = 1;
            n.pn = 1 + self.o.pass_cost;
            n.dn = 1;
            self.stats.nodes = self.nodes.len();
            return;
        }
        if moves.is_empty() {
            // the defender has no move that matters: every reply loses (attacker proven); an attacker with no
            // candidate is simply not proven
            return self.set(i, !or);
        }
        // a defender node whose pass was proven: replay that proof against every reply now, so the node's proof
        // number counts only the replies that break it
        let tmpl = if self.nodes[i as usize].stage == 2 && self.o.simulate {
            self.pass_of.get(&i).copied().filter(|&t| self.nodes[t as usize].pn == 0)
        } else {
            None
        };
        let first = self.nodes.len() as u32;
        for &(m, w) in &moves {
            // cheap terminal checks for the child
            pos.make(m as usize);
            let simmed = tmpl.is_some_and(|t| {
                self.stats.sim_tries += 1;
                let mut budget = self.o.sim_budget;
                let ok = self.simulate(pos, t, depth + 1, &mut budget);
                if ok {
                    self.stats.sim_hits += 1;
                    let key = pos.canon_key();
                    self.store(key, att);
                }
                ok
            });
            let (pn, dn) = if simmed {
                (0, INF)
            } else if pos.winner != 0 {
                if pos.winner == att { (0, INF) } else { (INF, 0) }
            } else if let Some(wn) = self.cached(pos.canon_key()) {
                self.stats.cache_hits += 1;
                if wn == att { (0, INF) } else { (INF, 0) }
            } else if pos.winning_move(pos.to_move).is_some() {
                if pos.to_move == att { (0, INF) } else { (INF, 0) }
            } else if or {
                // child is a defender node: proof number grows with how many replies it is likely to need
                (w.max(1), 1)
            } else {
                (1, w)
            };
            pos.undo();
            self.nodes.push(PNode { parent: i, first: 0, nch: 0, mv: m, pn, dn, depth: depth + 1, expanded: pn == 0 || dn == 0, stage: 0 });
        }
        self.stats.nodes = self.nodes.len();
        let n = &mut self.nodes[i as usize];
        n.first = first;
        n.nch = moves.len() as u16;
        n.expanded = true;
        if n.stage == 2 {
            n.stage = 0;
        }
    }

    /// The main line of a proof: attacker's proven move, the defender's reply needing the largest proof.
    pub fn main_line(&self) -> Vec<usize> {
        let mut out = Vec::new();
        let mut i = 0u32;
        let mut pos = self.root.clone();
        for _ in 0..60 {
            let n = self.nodes[i as usize];
            if n.nch == 0 {
                break;
            }
            let or = pos.to_move == self.attacker;
            let mut best = u32::MAX;
            for k in 0..n.nch as u32 {
                let c = n.first + k;
                let cn = &self.nodes[c as usize];
                if or && cn.pn == 0 {
                    best = c;
                    break;
                }
                if !or && (best == u32::MAX || cn.nch > self.nodes[best as usize].nch) {
                    best = c;
                }
            }
            if best == u32::MAX {
                break;
            }
            i = best;
            let m = self.nodes[i as usize].mv as usize;
            out.push(m);
            pos.make(m);
        }
        out
    }

    /// Nodes in the proof tree (attacker: one proven child; defender: all children).
    pub fn proof_size(&self) -> usize {
        if self.nodes[0].pn != 0 {
            return 0;
        }
        let mut n = 0;
        let mut stack = vec![(0u32, self.root.to_move == self.attacker)];
        while let Some((i, or)) = stack.pop() {
            n += 1;
            let nd = self.nodes[i as usize];
            if nd.nch == 0 {
                continue;
            }
            if or {
                if let Some(c) = (0..nd.nch as u32).map(|k| nd.first + k).find(|&c| self.nodes[c as usize].pn == 0) {
                    stack.push((c, false));
                }
            } else {
                for k in 0..nd.nch as u32 {
                    stack.push((nd.first + k, true));
                }
                // replies proven by replaying the pass proof rely on it
                if let Some(&t) = self.pass_of.get(&i) {
                    if self.nodes[t as usize].pn == 0 {
                        stack.push((t, true));
                    }
                }
            }
        }
        n
    }
}

impl ProveStats {
    fn add(&mut self, o: &ProveStats) {
        self.nodes += o.nodes;
        self.expansions += o.expansions;
        self.full_width += o.full_width;
        self.zone_nodes += o.zone_nodes;
        self.forced_nodes += o.forced_nodes;
        self.cache_hits += o.cache_hits;
        self.sim_tries += o.sim_tries;
        self.sim_hits += o.sim_hits;
        self.pass_nodes += o.pass_nodes;
        self.pass_proven += o.pass_proven;
        self.sim_fail_leaf += o.sim_fail_leaf;
        self.sim_new_reply += o.sim_new_reply;
        for k in 0..5 {
            self.sim_fail[k] += o.sim_fail[k];
        }
    }
}

/// Iterative widening: proves with the narrowest attacker width first (narrow searches reach deeper; the bench
/// proves the most at width 4) and retries wider while unproven, each attempt with the full node budget. Proven
/// positions carry over through the shared cache. Returns the last prover and the stats of all attempts.
pub fn prove_widening<'a>(root: &Position, attacker: u8, o: &ProveOpts, cache: &'a Cache, widths: &[usize]) -> (Option<bool>, Prover<'a>, ProveStats) {
    let mut total = ProveStats::default();
    let mut k = 0;
    loop {
        let mut oo = o.clone();
        oo.attacker_width = widths[k];
        let mut p = Prover::with_attacker(root.clone(), attacker, oo, cache);
        let r = p.run();
        total.add(&p.stats);
        k += 1;
        if r == Some(true) || k == widths.len() {
            return (r, p, total);
        }
    }
}
