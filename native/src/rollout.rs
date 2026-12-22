//! Fast heuristic playouts (the same policy as the GPU kernel, kernels/rollout.cu), and a UCT opening explorer
//! that merges symmetric positions and transpositions and evaluates leaves with batches of playouts.

use crate::board::*;
use crate::eval::move_score;
use crate::play::Rng;
use std::collections::HashMap;

/// Policy: win if possible; answer a five-threat (block, or capture out of it); otherwise sample among the 8 best
/// cells within distance 2 of a stone, weighted by the move-ordering score (sharpened by `sharp`).
pub fn rollout(pos: &mut Position, rng: &mut Rng, max_plies: usize, sharp: f64) -> u8 {
    let start = pos.move_count;
    let t = tables();
    let mut buf: Vec<u16> = Vec::with_capacity(16);
    let mut top: [(f64, u16); 8] = [(0.0, 0); 8];
    let mut winner = 0;
    while pos.move_count - start < max_plies {
        if pos.winner != 0 {
            winner = pos.winner;
            break;
        }
        let me = pos.to_move;
        let opp = 3 - me;
        if let Some(w) = pos.winning_move(me) {
            pos.make(w);
            continue;
        }
        if pos.n4(opp) > 0 {
            buf.clear();
            pos.capture_moves(me, &mut buf);
            let ncap = buf.len();
            pos.five_cells(opp, &mut buf);
            // prefer a block when there is one cell to block; with two or more, a capture is the only hope
            let nfive = buf.len() - ncap;
            let c = if nfive == 1 { buf[ncap] } else if ncap > 0 { buf[rng.below(ncap)] } else { buf[ncap + rng.below(nfive.max(1))] };
            pos.make(c as usize);
            continue;
        }
        let restrict = pos.move_count == 2 && pos.tournament;
        let near = if restrict { &pos.near[2] } else { &pos.near[1] };
        let mut n = 0usize;
        for &c in &t.onboard {
            let cu = c as usize;
            if pos.board[cu] != EMPTY || near[cu] == 0 || (restrict && t.cheb_center[cu] < 3) {
                continue;
            }
            let s = move_score(pos, cu, me).max(1.0);
            if n < 8 {
                top[n] = (s, c);
                n += 1;
                if n == 8 {
                    top.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
                }
            } else if s > top[7].0 {
                top[7] = (s, c);
                let mut i = 7;
                while i > 0 && top[i].0 > top[i - 1].0 {
                    top.swap(i, i - 1);
                    i -= 1;
                }
            }
        }
        if n == 0 {
            break;
        }
        let mut tot = 0.0;
        let mut w = [0.0f64; 8];
        for i in 0..n {
            w[i] = top[i].0.powf(sharp);
            tot += w[i];
        }
        let mut x = rng.f64() * tot;
        let mut pick = top[0].1;
        for i in 0..n {
            x -= w[i];
            if x <= 0.0 {
                pick = top[i].1;
                break;
            }
        }
        pos.make(pick as usize);
    }
    if winner == 0 {
        winner = pos.winner;
    }
    while pos.move_count > start {
        pos.undo();
    }
    winner
}

/// One node of the opening explorer, keyed by canonical key.
#[derive(Clone, Default)]
pub struct Node {
    pub visits: f64,
    /// sum of results from the point of view of the player who moved INTO this node (1 win, 0.5 draw, 0 loss)
    pub wins: f64,
    pub children: Vec<(u16, u64)>,
    pub expanded: bool,
    pub terminal: u8,
}

pub struct Explorer {
    pub nodes: HashMap<u64, Node>,
    pub tournament: bool,
    pub width: usize,
    pub c: f64,
}

impl Explorer {
    pub fn new(tournament: bool, width: usize) -> Explorer {
        let mut e = Explorer { nodes: HashMap::new(), tournament, width, c: 0.9 };
        let mut p = Position::new(tournament);
        p.make(CENTER);
        e.nodes.insert(p.canon_key(), Node::default());
        e
    }

    /// Children of a position: the `width` best by move ordering, one per symmetry class (all at the root).
    pub fn expand(&mut self, pos: &mut Position) {
        let key = pos.canon_key();
        if self.nodes.get(&key).is_some_and(|n| n.expanded) {
            return;
        }
        let t = tables();
        let me = pos.to_move;
        let stab = pos.stabilizer();
        let restrict = pos.move_count == 2 && pos.tournament;
        let near = if restrict { &pos.near[2] } else { &pos.near[1] };
        let mut cands: Vec<(f64, usize)> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let so = &t.sym[pos.canon_sym()];
        for &c in &t.onboard {
            let c = c as usize;
            if !pos.is_legal(c) || (near[c] == 0 && pos.move_count > 1) {
                continue;
            }
            let rep = stab.iter().map(|&s| t.sym[s][c]).min().unwrap();
            if !seen.insert(rep) {
                continue;
            }
            cands.push((move_score(pos, c, me) - so[c] as f64 * 1e-6, c));
        }
        cands.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap());
        let width = if pos.move_count <= 1 { cands.len() } else { self.width };
        cands.truncate(width);
        let mut ch = Vec::new();
        for (_, c) in cands {
            pos.make(c);
            let k = pos.canon_key();
            let term = pos.winner;
            pos.undo();
            ch.push((c as u16, k));
            let e = self.nodes.entry(k).or_default();
            e.terminal = term;
        }
        let n = self.nodes.get_mut(&key).unwrap();
        n.children = ch;
        n.expanded = true;
    }

    /// Selects a leaf by UCT from the start position (after K10); returns its move path (excluding K10).
    pub fn select(&mut self, expand_at: f64) -> Vec<usize> {
        let mut pos = Position::new(self.tournament);
        pos.make(CENTER);
        let mut path = Vec::new();
        loop {
            let key = pos.canon_key();
            let (visits, expanded, term) = {
                let n = &self.nodes[&key];
                (n.visits, n.expanded, n.terminal)
            };
            if term != 0 {
                return path;
            }
            if !expanded {
                if visits >= expand_at || pos.move_count <= 1 {
                    self.expand(&mut pos);
                } else {
                    return path;
                }
            }
            let n = &self.nodes[&key];
            if n.children.is_empty() {
                return path;
            }
            let ln = (n.visits.max(1.0)).ln();
            let mut best = (f64::MIN, 0usize);
            for (i, &(_, ck)) in n.children.iter().enumerate() {
                let ch = &self.nodes[&ck];
                let u = if ch.visits == 0.0 {
                    1e9 - i as f64
                } else {
                    let q = if ch.terminal != 0 { 1.0 } else { ch.wins / ch.visits };
                    q + self.c * (ln / ch.visits).sqrt()
                };
                if u > best.0 {
                    best = (u, i);
                }
            }
            let m = n.children[best.1].0 as usize;
            pos.make(m);
            path.push(m);
            // virtual visit so a batch spreads out
            let ck = pos.canon_key();
            self.nodes.get_mut(&ck).unwrap().visits += 1.0;
            self.nodes.get_mut(&ck).unwrap().wins += 0.0;
        }
    }

    /// Adds `wins1`/`n` (Player 1's score over n playouts) along `path`, undoing the virtual visits of `select`.
    pub fn backup(&mut self, path: &[usize], wins1: f64, n: f64) {
        let mut pos = Position::new(self.tournament);
        pos.make(CENTER);
        let rk = pos.canon_key();
        self.nodes.get_mut(&rk).unwrap().visits += n;
        for &m in path {
            let mover = pos.to_move;
            pos.make(m);
            let k = pos.canon_key();
            let e = self.nodes.get_mut(&k).unwrap();
            e.visits += n - 1.0;
            e.wins += if mover == 1 { wins1 } else { n - wins1 };
        }
    }
}

// ------------------------------------------------------------------ pattern tables (shared with the GPU kernel)

/// Cell states in a pattern index, relative to the player to move.
pub const P_EMPTY: u32 = 0;
pub const P_MINE: u32 = 1;
pub const P_THEIRS: u32 = 2;
pub const P_OFF: u32 = 3;

/// For a line through an empty cell c, the 8 cells c-4d..c-d, c+d..c+4d (2 bits each, nearest first on each side:
/// bits 0-7 the minus side c-d..c-4d, bits 8-15 the plus side c+d..c+4d) index two tables: the window part of the
/// move score along that line (LINE_F summed over the five windows through c that lie on the board) and packed
/// capture counts (capture moves, capture threats, captures stopped, hanging pairs made; 4 bits each).
pub fn pattern_tables() -> (Vec<i32>, Vec<u32>) {
    let mut line = vec![0i32; 1 << 16];
    let mut caps = vec![0u32; 1 << 16];
    for idx in 0..(1u32 << 16) {
        // cells at offsets -4..4 (0 = c, empty)
        let cell = |k: i32| -> u32 {
            if k == 0 {
                P_EMPTY
            } else if k < 0 {
                (idx >> (2 * (-k - 1))) & 3
            } else {
                (idx >> (8 + 2 * (k - 1))) & 3
            }
        };
        let mut s = 0i32;
        for start in -4..=0 {
            let (mut a, mut o, mut off) = (0usize, 0usize, false);
            for k in start..start + 5 {
                match cell(k) {
                    P_MINE => a += 1,
                    P_THEIRS => o += 1,
                    P_OFF => off = true,
                    _ => {}
                }
            }
            if !off {
                s += LINE_F[a][o];
            }
        }
        line[idx as usize] = s;
        let (mut cm, mut ct, mut cs, mut hg) = (0u32, 0u32, 0u32, 0u32);
        for sgn in [-1i32, 1] {
            let (b1, b2, b3, bm) = (cell(sgn), cell(2 * sgn), cell(3 * sgn), cell(-sgn));
            if b1 == P_THEIRS && b2 == P_THEIRS {
                if b3 == P_MINE {
                    cm += 1;
                } else if b3 == P_EMPTY {
                    ct += 1;
                }
            } else if b1 == P_MINE && b2 == P_MINE {
                if b3 == P_THEIRS {
                    cs += 1;
                }
            } else if b1 == P_MINE && b2 != P_MINE && bm != P_MINE && ((bm == P_THEIRS && b2 == P_EMPTY) || (bm == P_EMPTY && b2 == P_THEIRS)) {
                hg += 1;
            }
        }
        caps[idx as usize] = cm | (ct << 4) | (cs << 8) | (hg << 12);
    }
    (line, caps)
}

/// Pattern index of the line through c in direction d, for player `me`.
#[inline]
pub fn pattern_index(board: &[u8; SIZE], c: usize, d: isize, me: u8) -> u32 {
    let rel = |v: u8| -> u32 {
        if v == EMPTY {
            P_EMPTY
        } else if v == OFF {
            P_OFF
        } else if v == me {
            P_MINE
        } else {
            P_THEIRS
        }
    };
    let mut idx = 0u32;
    for k in 1..=4isize {
        let m = c as isize - k * d;
        let p = c as isize + k * d;
        let vm = if m >= 0 && (m as usize) < SIZE { board[m as usize] } else { OFF };
        let vp = if p >= 0 && (p as usize) < SIZE { board[p as usize] } else { OFF };
        idx |= rel(vm) << (2 * (k - 1));
        idx |= rel(vp) << (8 + 2 * (k - 1));
    }
    idx
}

/// `move_score` computed from the pattern tables (what the GPU kernel does).
pub fn pattern_move_score(pos: &Position, c: usize, me: u8, tabs: &(Vec<i32>, Vec<u32>)) -> f64 {
    let (mut s, mut cm, mut ct, mut cs, mut hg) = (0i64, 0u32, 0u32, 0u32, 0u32);
    for d in DIRS4 {
        let i = pattern_index(&pos.board, c, d, me) as usize;
        s += tabs.0[i] as i64;
        let k = tabs.1[i];
        cm += k & 15;
        ct += (k >> 4) & 15;
        cs += (k >> 8) & 15;
        hg += (k >> 12) & 15;
    }
    let cap_me = pos.captures[me as usize] as usize;
    let cap_op = pos.captures[3 - me as usize] as usize;
    let mut v = s as f64;
    v += cm as f64 * if cap_me == 4 { 4_000_000.0 } else { 60.0 + (crate::eval::CAPE[cap_me + 1] - crate::eval::CAPE[cap_me]) as f64 };
    v += ct as f64 * (18.0 + 6.0 * cap_me as f64);
    v += cs as f64 * if cap_op == 4 { 900_000.0 } else { 40.0 + 0.8 * (crate::eval::CAPE[cap_op + 1] - crate::eval::CAPE[cap_op]) as f64 };
    v -= hg as f64 * (25.0 + 8.0 * cap_op as f64);
    v
}
