//! Best-first game-tree builder (the game tree view and the opening book).
//!
//! The tree grows where play is critical: from the root it descends by a UCT-like rule over minimax values
//! (exploit the best line, explore by visit counts), expands the leaf it reaches, and backs minimax values up the
//! path. Each new child is scored by a small search and probed for a forced win by continuous fours (VCF); a
//! proven result propagates (a node is won when one child is lost for the opponent, lost when every child is won
//! for the opponent). Positions equal up to symmetry or move order are stored once: later copies are links.
//!
//! Nodes are 40 bytes, children of a node are contiguous, so a million-node tree is 40 MB.

use crate::board::*;
use crate::eval::move_score;
use crate::search::*;
use crate::threat::Vcf;
use std::collections::HashMap;

pub const F_EXPANDED: u8 = 1;
pub const F_TERMINAL: u8 = 2; // the move into this node won (five or captures)
pub const F_PROVEN: u8 = 4; // value is exact (win or loss)
pub const F_LINK: u8 = 8; // transposition: see `link`
pub const F_VCF: u8 = 16; // the side to move here has a VCF win
pub const F_PENDING: u8 = 64; // being expanded by a worker
pub const F_DONE: u8 = 32; // nothing left to expand below (all children proven, links or exhausted)

/// 40 bytes, C layout: the browser reads the node array straight out of WebAssembly memory.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct Node {
    pub key: u64,
    pub parent: u32,
    pub first: u32,
    pub link: u32,
    /// value from the side to move at this node (negamax convention)
    pub val: i32,
    pub visits: u32,
    pub mv: u16,
    pub nch: u16,
    pub depth: u16,
    pub flags: u8,
}

#[derive(Clone, Debug)]
pub struct TreeOpts {
    /// children per expanded node (one per symmetry class), all moves at the root when 0 at root
    pub width: usize,
    pub root_width: usize,
    /// search depth used to score each new child (0: quiescence only)
    pub probe_depth: i32,
    pub probe_nodes: u64,
    pub vcf_nodes: u64,
    pub vcf_depth: i32,
    /// exploration constant
    pub c: f64,
    pub beam: usize,
    /// plies below the root beyond which nodes are not expanded
    pub max_depth: u16,
}
impl Default for TreeOpts {
    fn default() -> Self {
        TreeOpts { width: 6, root_width: 12, probe_depth: 1, probe_nodes: 4000, vcf_nodes: 300, vcf_depth: 6, c: 0.35, beam: 10, max_depth: 24 }
    }
}

pub struct Tree {
    pub nodes: Vec<Node>,
    pub root_moves: Vec<usize>,
    pub tournament: bool,
    pub by_key: HashMap<u64, u32>,
    pub o: TreeOpts,
    pub searcher: Searcher,
    pub engine_nodes: u64,
    pub expansions: u64,
    /// selection starts here (0: the root)
    pub focus: u32,
}

/// Value scale for selection: maps an engine score to (-1, 1).
fn squash(v: i32) -> f64 {
    if v > WIN_BOUND {
        1.0
    } else if v < -WIN_BOUND {
        -1.0
    } else {
        (v as f64 / 500.0).tanh() * 0.98
    }
}

pub struct Expansion {
    pub children: Vec<(u16, u64, i32, u8)>,
    pub nodes: u64,
}

/// Children of `pos` with their values (from the child's side to move), the moves chosen by `width`.
pub fn expand_position(s: &mut Searcher, pos: &mut Position, o: &TreeOpts, width: usize) -> Expansion {
    let t = tables();
    let me = pos.to_move;
    let mut nodes = 0u64;
    let mut cands: Vec<(usize, f64)> = s.root_moves(pos, false);
    cands.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
    // a five-threat against us leaves only the blocks and captures; a winning move ends it
    if let Some(w) = pos.winning_move(me) {
        cands.retain(|c| c.0 == w);
    }
    cands.truncate(width.max(1));
    let mut out = Vec::with_capacity(cands.len());
    // one continuous-four solver for all children, so its table of failed searches carries over between them
    let mut v = Vcf::with_bits(o.vcf_nodes, 13);
    for (c, _) in cands {
        pos.make(c);
        let key = pos.canon_key();
        let (val, flags) = if pos.winner != 0 {
            (-(WIN - 1), F_TERMINAL | F_PROVEN)
        } else {
            if let Some(line) = v.solve(pos, o.vcf_depth) {
                nodes += v.nodes;
                (WIN - line.len() as i32, F_VCF | F_PROVEN)
            } else {
                nodes += v.nodes;
                let (val, n) = s.probe(pos, o.probe_depth, o.probe_nodes, o.beam);
                nodes += n;
                (val, 0)
            }
        };
        pos.undo();
        out.push((c as u16, key, val, flags));
    }
    let _ = t;
    let _ = move_score;
    Expansion { children: out, nodes }
}

impl Tree {
    pub fn new(root_moves: &[usize], tournament: bool, o: TreeOpts) -> std::result::Result<Tree, String> {
        let pos = Position::from_moves(root_moves, tournament)?;
        let key = pos.canon_key();
        let mut t = Tree {
            nodes: Vec::with_capacity(1 << 16),
            root_moves: root_moves.to_vec(),
            tournament,
            by_key: HashMap::new(),
            o,
            searcher: Searcher::new(18),
            engine_nodes: 0,
            expansions: 0,
            focus: 0,
        };
        let flags = if pos.winner != 0 { F_TERMINAL | F_PROVEN } else { 0 };
        t.nodes.push(Node { key, parent: u32::MAX, first: 0, link: u32::MAX, val: if pos.winner != 0 { -(WIN - 1) } else { 0 }, visits: 0, mv: u16::MAX, nch: 0, depth: 0, flags });
        t.by_key.insert(key, 0);
        Ok(t)
    }

    pub fn position_of(&self, mut i: u32) -> Position {
        let mut path = Vec::new();
        while i != 0 && i != u32::MAX {
            path.push(self.nodes[i as usize].mv as usize);
            i = self.nodes[i as usize].parent;
        }
        let mut p = Position::from_moves(&self.root_moves, self.tournament).unwrap();
        for &m in path.iter().rev() {
            p.make(m);
        }
        p
    }

    pub fn path_moves(&self, mut i: u32) -> Vec<usize> {
        let mut path = Vec::new();
        while i != 0 && i != u32::MAX {
            path.push(self.nodes[i as usize].mv as usize);
            i = self.nodes[i as usize].parent;
        }
        path.reverse();
        path
    }

    /// The node holding the value of i (follows a transposition link).
    #[inline]
    pub fn target(&self, i: u32) -> u32 {
        let n = &self.nodes[i as usize];
        if n.flags & F_LINK != 0 { n.link } else { i }
    }

    /// Adds the children of node i from an expansion.
    pub fn attach(&mut self, i: u32, ex: Expansion) {
        self.engine_nodes += ex.nodes;
        self.expansions += 1;
        let first = self.nodes.len() as u32;
        let depth = self.nodes[i as usize].depth + 1;
        for (mv, key, val, flags) in ex.children {
            let mut f = flags;
            let mut link = u32::MAX;
            if let Some(&j) = self.by_key.get(&key) {
                link = j;
                f |= F_LINK;
            }
            let idx = self.nodes.len() as u32;
            if link == u32::MAX {
                self.by_key.insert(key, idx);
            }
            self.nodes.push(Node { key, parent: i, first: 0, link, val, visits: 0, mv, nch: 0, depth, flags: f });
        }
        let nch = (self.nodes.len() as u32 - first) as u16;
        let n = &mut self.nodes[i as usize];
        n.flags &= !F_PENDING;
        n.first = first;
        n.nch = nch;
        n.flags |= F_EXPANDED;
    }

    /// Recomputes node i's value from its children (negamax, links followed); proven status propagates.
    pub fn update(&mut self, i: u32) {
        let n = self.nodes[i as usize];
        if n.nch == 0 || n.flags & F_TERMINAL != 0 {
            return;
        }
        let mut best = -INF;
        let mut all_proven = true;
        let mut won = false;
        for k in 0..n.nch as u32 {
            let c = self.target(n.first + k);
            let cn = &self.nodes[c as usize];
            let v = -cn.val;
            if v > best {
                best = v;
            }
            let proven = cn.flags & F_PROVEN != 0;
            if proven && v > WIN_BOUND {
                won = true;
            }
            if !proven {
                all_proven = false;
            }
        }
        // with a pruned move list, "every child lost" is only a proof when every legal reply was a child: the
        // replies to a five threat (all blocks and captures) are exactly what expand_position keeps then
        let pos_forced = all_proven && best < -WIN_BOUND && self.forced_complete(i);
        let nn = &mut self.nodes[i as usize];
        nn.val = best;
        if won || pos_forced {
            nn.flags |= F_PROVEN;
        } else {
            nn.flags &= !F_PROVEN;
        }
    }

    /// True when node i's children are all the replies that matter: the opponent has a five threat, so only the
    /// blocks and captures can avoid losing, and all of them were expanded.
    fn forced_complete(&self, i: u32) -> bool {
        let p = self.position_of(i);
        let opp = 3 - p.to_move;
        if p.n4(opp) == 0 {
            return false;
        }
        let mut v = Vec::new();
        p.five_cells(opp, &mut v);
        p.capture_moves(p.to_move, &mut v);
        v.sort_unstable();
        v.dedup();
        // symmetry-merged children could be fewer than the cells; compare up to the stabilizer
        let n = self.nodes[i as usize].nch as usize;
        n >= 1 && (n == v.len() || p.stabilizer().len() > 1)
    }

    /// One step: select a leaf, expand it, back up. Returns false when the root is proven or nothing is left.
    pub fn grow(&mut self) -> bool {
        let Some((leaf, mut pos)) = self.select() else { return false };
        let width = if leaf == 0 { self.o.root_width } else { self.o.width };
        let o = self.o.clone();
        let ex = expand_position(&mut self.searcher, &mut pos, &o, width);
        self.attach(leaf, ex);
        self.backup(leaf);
        true
    }

    /// Selects leaves for a batch (virtual visits keep a batch apart); returns them with their positions.
    pub fn select_batch(&mut self, n: usize) -> Vec<(u32, Position)> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for _ in 0..n * 2 {
            if out.len() >= n {
                break;
            }
            let Some((leaf, pos)) = self.select() else { continue };
            // virtual visit along the path
            let mut i = leaf;
            while i != u32::MAX {
                self.nodes[i as usize].visits += 1;
                i = self.nodes[i as usize].parent;
            }
            if seen.insert(leaf) {
                self.nodes[leaf as usize].flags |= F_PENDING;
                out.push((leaf, pos));
            }
        }
        out
    }

    fn select(&mut self) -> Option<(u32, Position)> {
        if self.exhausted() {
            return None;
        }
        let mut i = self.target(self.focus);
        let mut pos = self.position_of(i);
        loop {
            let n = self.nodes[i as usize];
            if n.flags & (F_TERMINAL | F_LINK) != 0 {
                return None;
            }
            if n.flags & F_EXPANDED == 0 {
                if n.flags & F_PENDING != 0 {
                    return None;
                }
                if n.flags & F_PROVEN != 0 || n.depth >= self.o.max_depth {
                    self.nodes[i as usize].flags |= F_DONE;
                    return None;
                }
                return Some((i, pos));
            }
            if n.nch == 0 {
                return None;
            }
            let ln = ((n.visits + 1) as f64).ln();
            let mut best = (f64::MIN, u32::MAX);
            let mut pending = false;
            for k in 0..n.nch as u32 {
                let ci = n.first + k;
                let c = &self.nodes[ci as usize];
                if c.flags & F_PENDING != 0 {
                    pending = true;
                    continue;
                }
                let tv = &self.nodes[self.target(ci) as usize];
                // skip what cannot change: proven children, links, terminal
                if tv.flags & F_PROVEN != 0 || c.flags & (F_LINK | F_TERMINAL | F_DONE) != 0 {
                    continue;
                }
                let q = squash(-tv.val);
                let u = q + self.o.c * (ln / (c.visits as f64 + 1.0)).sqrt();
                if u > best.0 {
                    best = (u, ci);
                }
            }
            if best.1 == u32::MAX {
                if pending {
                    return None;
                }
                // exhausted: mark it so the parent stops choosing it; the root's exhaustion ends growth
                self.nodes[i as usize].flags |= F_DONE;
                return None;
            }
            i = best.1;
            pos.make(self.nodes[i as usize].mv as usize);
        }
    }

    /// Nothing left to grow below the focus.
    pub fn exhausted(&self) -> bool {
        let n = &self.nodes[self.target(self.focus) as usize];
        n.flags & (F_DONE | F_TERMINAL) != 0 || (n.flags & F_PROVEN != 0 && n.flags & F_EXPANDED != 0)
    }

    pub fn backup(&mut self, mut i: u32) {
        while i != u32::MAX {
            self.update(i);
            self.nodes[i as usize].visits += 1;
            i = self.nodes[i as usize].parent;
        }
    }

    /// Re-propagates values after a batch (virtual visits already counted).
    pub fn backup_values(&mut self, mut i: u32) {
        while i != u32::MAX {
            self.update(i);
            i = self.nodes[i as usize].parent;
        }
    }

    /// Expands node i now (user request), with `width` children.
    pub fn expand_now(&mut self, i: u32, width: usize) {
        let n = self.nodes[i as usize];
        if n.flags & (F_EXPANDED | F_TERMINAL | F_LINK) != 0 {
            return;
        }
        let mut pos = self.position_of(i);
        let o = self.o.clone();
        let ex = expand_position(&mut self.searcher, &mut pos, &o, width);
        self.attach(i, ex);
        self.backup(i);
    }

    /// Principal variation from node i (through links).
    pub fn pv(&self, i: u32, max: usize) -> Vec<u32> {
        let mut out = Vec::new();
        let mut cur = self.target(i);
        for _ in 0..max {
            let n = &self.nodes[cur as usize];
            if n.nch == 0 {
                break;
            }
            let mut best = (i32::MIN, u32::MAX);
            for k in 0..n.nch as u32 {
                let v = -self.nodes[self.target(n.first + k) as usize].val;
                if v > best.0 {
                    best = (v, n.first + k);
                }
            }
            out.push(best.1);
            cur = self.target(best.1);
        }
        out
    }

    /// Finds or adds the child of i reached by `mv`; returns its index.
    pub fn child_by_move(&mut self, i: u32, mv: usize) -> Option<u32> {
        let ti = self.target(i);
        let n = self.nodes[ti as usize];
        let pos = self.position_of(ti);
        if !pos.is_legal(mv) {
            return None;
        }
        let t = tables();
        let stab = pos.stabilizer();
        for k in 0..n.nch as u32 {
            let c = n.first + k;
            let cm = self.nodes[c as usize].mv as usize;
            if stab.iter().any(|&s| t.sym[s][cm] as usize == mv) {
                return Some(c);
            }
        }
        // not in the tree: add it as an extra child (children must stay contiguous, so move the block)
        let mut p = pos.clone();
        p.make(mv);
        let key = p.canon_key();
        let (val, flags) = if p.winner != 0 {
            (-(WIN - 1), F_TERMINAL | F_PROVEN)
        } else {
            let o = self.o.clone();
            let (v, nodes) = self.searcher.probe(&mut p, o.probe_depth.max(2), o.probe_nodes * 4, o.beam);
            self.engine_nodes += nodes;
            (v, 0)
        };
        let first = self.nodes.len() as u32;
        let old: Vec<Node> = (0..n.nch as u32).map(|k| self.nodes[(n.first + k) as usize]).collect();
        for (k, mut c) in old.into_iter().enumerate() {
            // the old child moves: re-point its children's parent index and the key map
            let old_idx = n.first + k as u32;
            let new_idx = first + k as u32;
            c.parent = ti;
            if c.nch > 0 {
                for q in 0..c.nch as u32 {
                    self.nodes[(c.first + q) as usize].parent = new_idx;
                }
            }
            if self.by_key.get(&c.key) == Some(&old_idx) {
                self.by_key.insert(c.key, new_idx);
            }
            // links that pointed at the old index
            self.nodes.push(c);
            self.relink(old_idx, new_idx);
            // the old slot becomes an orphan link to the new one
            let o = &mut self.nodes[old_idx as usize];
            o.flags = F_LINK;
            o.link = new_idx;
            o.parent = u32::MAX;
            o.nch = 0;
        }
        let mut f = flags;
        let mut link = u32::MAX;
        if let Some(&j) = self.by_key.get(&key) {
            link = j;
            f |= F_LINK;
        }
        let idx = self.nodes.len() as u32;
        if link == u32::MAX {
            self.by_key.insert(key, idx);
        }
        self.nodes.push(Node { key, parent: ti, first: 0, link, val, visits: 0, mv: mv as u16, nch: 0, depth: self.nodes[ti as usize].depth + 1, flags: f });
        let nn = &mut self.nodes[ti as usize];
        nn.first = first;
        nn.nch += 1;
        nn.flags |= F_EXPANDED;
        self.backup_values(ti);
        Some(idx)
    }

    fn relink(&mut self, from: u32, to: u32) {
        for n in self.nodes.iter_mut() {
            if n.flags & F_LINK != 0 && n.link == from {
                n.link = to;
            }
        }
    }

    /// Nodes in use (orphaned slots left by `child_by_move` excluded).
    pub fn live(&self) -> usize {
        self.nodes.iter().filter(|n| n.parent != u32::MAX || n.mv == u16::MAX).count()
    }
}

/// Compact records for storage: parent u32, move u16, value i32, visits u32, flags u8 (15 bytes, little endian).
/// Children, depths, keys and transposition links are rebuilt on load.
impl Tree {
    pub fn to_compact(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.nodes.len() * 15);
        for n in &self.nodes {
            out.extend_from_slice(&n.parent.to_le_bytes());
            out.extend_from_slice(&n.mv.to_le_bytes());
            out.extend_from_slice(&n.val.to_le_bytes());
            out.extend_from_slice(&n.visits.to_le_bytes());
            out.push(n.flags & (F_EXPANDED | F_TERMINAL | F_PROVEN | F_VCF));
        }
        out
    }

    /// A smaller tree for the page: the root, and the children of every kept node that was visited at least
    /// `min_visits` times (children below that are kept as leaves). Renumbered breadth first, siblings contiguous.
    pub fn pruned(&self, min_visits: u32) -> Vec<u8> {
        let mut order: Vec<u32> = vec![0];
        let mut expanded_kept: Vec<bool> = Vec::new();
        let mut k = 0;
        while k < order.len() {
            let i = order[k] as usize;
            k += 1;
            let nd = &self.nodes[i];
            let keep = nd.nch > 0 && nd.flags & F_LINK == 0 && (i == 0 || nd.visits >= min_visits);
            if keep {
                for q in 0..nd.nch as u32 {
                    order.push(nd.first + q);
                }
            }
            expanded_kept.push(keep);
        }
        let mut map = vec![u32::MAX; self.nodes.len()];
        for (j, &i) in order.iter().enumerate() {
            map[i as usize] = j as u32;
        }
        let mut out = Vec::with_capacity(order.len() * 15);
        for (j, &i) in order.iter().enumerate() {
            let nd = &self.nodes[i as usize];
            let parent = if nd.parent == u32::MAX { u32::MAX } else { map[nd.parent as usize] };
            let mut flags = nd.flags & (F_EXPANDED | F_TERMINAL | F_PROVEN | F_VCF);
            if !expanded_kept[j] {
                flags &= !F_EXPANDED;
            }
            out.extend_from_slice(&parent.to_le_bytes());
            out.extend_from_slice(&nd.mv.to_le_bytes());
            out.extend_from_slice(&nd.val.to_le_bytes());
            out.extend_from_slice(&nd.visits.to_le_bytes());
            out.push(flags);
        }
        out
    }

    /// The whole tree as a file: "PNT1", tournament (u16), root move count (u16), root moves (u16 each), then
    /// `to_compact` records.
    pub fn save(&self, path: &str) -> std::io::Result<()> {
        let mut out = b"PNT1".to_vec();
        out.extend_from_slice(&(self.tournament as u16).to_le_bytes());
        out.extend_from_slice(&(self.root_moves.len() as u16).to_le_bytes());
        for &m in &self.root_moves {
            out.extend_from_slice(&(m as u16).to_le_bytes());
        }
        out.extend_from_slice(&self.to_compact());
        std::fs::write(path, out)
    }

    pub fn load(path: &str, o: TreeOpts) -> std::result::Result<Tree, String> {
        let d = std::fs::read(path).map_err(|e| e.to_string())?;
        if d.len() < 8 || &d[..4] != b"PNT1" {
            return Err("not a tree file".into());
        }
        let tournament = u16::from_le_bytes([d[4], d[5]]) != 0;
        let n = u16::from_le_bytes([d[6], d[7]]) as usize;
        let moves: Vec<usize> = (0..n).map(|k| u16::from_le_bytes([d[8 + 2 * k], d[9 + 2 * k]]) as usize).collect();
        let mut t = Tree::from_compact(&moves, tournament, o, &d[8 + 2 * n..])?;
        // a saved tree has no work in flight; recount what the engine did is unknown, so start from zero
        for n in t.nodes.iter_mut() {
            n.flags &= !(F_PENDING | F_DONE);
        }
        Ok(t)
    }

    /// Rebuilds a tree from compact records (parents before children, siblings contiguous, as written above).
    pub fn from_compact(root_moves: &[usize], tournament: bool, o: TreeOpts, data: &[u8]) -> std::result::Result<Tree, String> {
        let mut t = Tree::new(root_moves, tournament, o)?;
        let cnt = data.len() / 15;
        if cnt == 0 {
            return Ok(t);
        }
        t.nodes.clear();
        t.by_key.clear();
        for k in 0..cnt {
            let b = &data[k * 15..k * 15 + 15];
            let parent = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
            let mv = u16::from_le_bytes([b[4], b[5]]);
            let val = i32::from_le_bytes([b[6], b[7], b[8], b[9]]);
            let visits = u32::from_le_bytes([b[10], b[11], b[12], b[13]]);
            t.nodes.push(Node { key: 0, parent, first: 0, link: u32::MAX, val, visits, mv, nch: 0, depth: 0, flags: b[14] });
        }
        for k in 1..cnt {
            let p = t.nodes[k].parent as usize;
            if p >= k {
                return Err("records out of order".into());
            }
            if t.nodes[p].nch == 0 {
                t.nodes[p].first = k as u32;
            }
            t.nodes[p].nch += 1;
            t.nodes[k].depth = t.nodes[p].depth + 1;
        }
        let mut pos = Position::from_moves(root_moves, tournament)?;
        t.nodes[0].key = pos.canon_key();
        let mut stack: Vec<(u32, bool)> = vec![(0, false)];
        while let Some((i, leaving)) = stack.pop() {
            if leaving {
                if i != 0 {
                    pos.undo();
                }
                continue;
            }
            if i != 0 {
                pos.make(t.nodes[i as usize].mv as usize);
                t.nodes[i as usize].key = pos.canon_key();
            }
            stack.push((i, true));
            let n = t.nodes[i as usize];
            for q in (0..n.nch as u32).rev() {
                stack.push((n.first + q, false));
            }
        }
        for k in 0..cnt {
            let key = t.nodes[k].key;
            match t.by_key.get(&key) {
                Some(&j) if (j as usize) != k => {
                    t.nodes[k].link = j;
                    t.nodes[k].flags |= F_LINK;
                }
                _ => {
                    t.by_key.insert(key, k as u32);
                }
            }
        }
        Ok(t)
    }
}
