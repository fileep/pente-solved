//! A18 M2 (docs/lab/a18-vleaf.md; design: docs/lab/a18-solver-design.md, "M2"): virtual leaf children at the
//! bitboard solver's defender nodes.
//!
//! `vleaf`: at a defender node the child of an answer r that captures nothing is predicted without the make where
//! it exits at once. Before the answers are tried the defender has no window holding four of its stones
//! (`can_win_bb` failed), so after r:
//! * `winner` stays 0;
//! * the attacker's windows holding four are the node's less those r blocks, which are exactly those whose empty
//!   cell is r. The child's winning move is the first of the node's five cells (the leading `nf5` answers, in
//!   window order) other than r: `first_five_cell_bb` takes the smallest window id;
//! * with no such cell and four captures, the child is made and searched as before (`find_capture_bb` depends on
//!   the stone order);
//! * else depth 0, a defender four through r and a failure-table hit (the child's key from the key deltas) are
//!   failures; otherwise the child is made and searched past the checks just done.
//!
//! The node count, the line, the zone (in record mode the windows through r are left out: r breaks them) and the
//! stone order (a make / undo that captures nothing leaves it as it was) are what the make and the call give, so
//! the search is the same, node for node. In record mode `note_reply_bb` reads the windows through such an answer
//! without its make too (`note_quiet_reply_bb`). `vleaf-check` plays each predicted child and reply and compares.
//!
//! `vleaf-stats`: the census of the children's exits per answer (whether it captures, record mode, exit) and the
//! solver's makes, printed at the end of `dfpn-tree`.

// without `vleaf-stats` the census parts are unused
#![cfg_attr(not(feature = "vleaf-stats"), allow(dead_code))]

#[cfg_attr(not(feature = "vleaf"), allow(unused_imports))]
use super::*;

pub(super) const EX_LIMIT: u8 = 0;
pub(super) const EX_WINNER: u8 = 1;
pub(super) const EX_FIVE: u8 = 2;
pub(super) const EX_CAPWIN: u8 = 3;
pub(super) const EX_DEPTH: u8 = 4;
pub(super) const EX_FOUR: u8 = 5;
pub(super) const EX_FAIL: u8 = 6;
pub(super) const EX_INTERIOR: u8 = 7;
const EX_NAMES: [&str; 8] = ["limit", "winner", "five", "capture-win", "depth", "defender-four", "fail-hit", "interior"];

/// Counter indices: the solver's makes (attacker nodes, defender nodes, `note_reply_bb`), the answers that capture
/// nothing and are searched as before because the attacker has four captures and no other five cell, then the
/// answers by (captures, record mode, exit) at `C_ANS`, and (`vleaf`) the predicted children by exit at `C_VIRT`.
pub(super) const C_ATT_MAKE: usize = 0;
pub(super) const C_DEF_MAKE: usize = 1;
pub(super) const C_REPLY_MAKE: usize = 2;
const C_FALLBACK: usize = 3;
const C_CHECK_BAD: usize = 4;
const C_ANS: usize = 8;
const C_VIRT: usize = 48;

#[cfg(feature = "vleaf-stats")]
static C: [std::sync::atomic::AtomicU64; 64] = [const { std::sync::atomic::AtomicU64::new(0) }; 64];

#[cfg(feature = "vleaf-stats")]
#[inline(always)]
pub(super) fn bump(i: usize) {
    C[i].fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// `vleaf-stats`: one answer tried; `caps4`: the attacker has four captures.
#[cfg(feature = "vleaf-stats")]
#[inline(always)]
pub(super) fn note_answer(cap: bool, record: bool, exit: u8, caps4: bool) {
    bump(C_ANS + (cap as usize * 2 + record as usize) * 8 + exit as usize);
    if !cap && caps4 && exit != EX_LIMIT && exit != EX_FIVE {
        bump(C_FALLBACK);
    }
}

/// The census lines (empty without `vleaf-stats`).
pub fn vleaf_report() -> Vec<String> {
    #[cfg(not(feature = "vleaf-stats"))]
    return Vec::new();
    #[cfg(feature = "vleaf-stats")]
    {
        let g = |i: usize| C[i].load(std::sync::atomic::Ordering::Relaxed);
        let (ma, md, mr) = (g(C_ATT_MAKE), g(C_DEF_MAKE), g(C_REPLY_MAKE));
        let m = (ma + md).max(1);
        let pct = |x: u64| 100.0 * x as f64 / m as f64;
        let mut out = vec![format!(
            "vleaf-stats: solver makes {} (attacker {ma}, defender {md}); record-mode reply makes {mr}",
            ma + md
        )];
        let mut early = [0u64; 8];
        let mut answers = 0u64;
        for cap in 0..2 {
            for rec in 0..2 {
                let base = C_ANS + (cap * 2 + rec) * 8;
                let n: u64 = (0..8).map(|e| g(base + e)).sum();
                answers += n;
                let parts: Vec<String> = (0..8).map(|e| format!("{} {}", EX_NAMES[e], g(base + e))).collect();
                out.push(format!(
                    "vleaf-stats answers ({}, {}): {n} = {:.1}% of makes; {}",
                    if cap == 1 { "capturing" } else { "non-capturing" },
                    if rec == 1 { "record" } else { "plain" },
                    pct(n),
                    parts.join(", ")
                ));
                if cap == 0 {
                    for e in 0..8 {
                        early[e] += g(base + e);
                    }
                }
            }
        }
        let fb = g(C_FALLBACK);
        let ex = early[EX_FIVE as usize] + early[EX_DEPTH as usize] + early[EX_FOUR as usize] + early[EX_FAIL as usize];
        out.push(format!(
            "vleaf-stats: early exits of non-capturing answers {ex} = {:.1}% of solver makes (five {:.1}%, depth {:.1}%, \
             defender four {:.1}%, fail hit {:.1}%; limit {}, capture-win {}); {answers} answers; non-capturing with four \
             captures and no other five cell (searched as before) {fb}; non-capturing interior {:.1}%",
            pct(ex),
            pct(early[EX_FIVE as usize]),
            pct(early[EX_DEPTH as usize]),
            pct(early[EX_FOUR as usize]),
            pct(early[EX_FAIL as usize]),
            early[EX_LIMIT as usize],
            early[EX_CAPWIN as usize],
            pct(early[EX_INTERIOR as usize]),
        ));
        let v: Vec<String> = (0..8).map(|e| format!("{} {}", EX_NAMES[e], g(C_VIRT + e))).collect();
        if (0..8).any(|e| g(C_VIRT + e) > 0) || g(C_CHECK_BAD) > 0 {
            out.push(format!("vleaf-stats: predicted children: {}; check mismatches {}", v.join(", "), g(C_CHECK_BAD)));
        }
        out
    }
}

#[cfg(feature = "vleaf")]
impl Vcf {
    /// `vleaf`: what `make(r)`, `attack_bb` at `ply` and `undo` give for the defender's answer r, which captures
    /// nothing, at a defender node at `depth` (module doc). `wm`: the first of the node's five cells other than r.
    #[inline(always)]
    pub(super) fn vleaf_child<const R: bool>(&mut self, pos: &mut Position, r: usize, wm: Option<usize>, depth: i32, ply: usize) -> bool {
        #[cfg(feature = "vleaf-check")]
        self.vleaf_check::<R>(pos, r, wm, depth);
        self.nodes += 1;
        if self.nodes > self.limit {
            vnote(self.record, EX_LIMIT);
            return false;
        }
        let def = pos.to_move;
        if let Some(wm) = wm {
            if self.record {
                self.zone_push(wm as u16);
                self.zone_att.push(wm as u16);
                self.note_window_cells_but_bb(pos, wm, 3 - def, r);
            }
            self.ensure_ply(ply);
            let l = &mut self.bufs[ply].line;
            l.clear();
            l.push(wm);
            vnote(self.record, EX_FIVE);
            return true;
        }
        if depth <= 0 {
            vnote(self.record, EX_DEPTH);
            return false;
        }
        if pos.makes_four_bb(def, r) {
            vnote(self.record, EX_FOUR);
            return false;
        }
        let key = self.vleaf_key::<R>(pos, def, r, depth);
        if self.failed.contains(key) {
            vnote(self.record, EX_FAIL);
            return false;
        }
        let won = self.vleaf_interior::<R>(pos, r, depth, ply, key);
        vnote(self.record, EX_INTERIOR);
        won
    }

    /// The child that does not exit at once: made and searched past the checks done (out of line, so the defender
    /// node's loop stays small).
    #[inline(never)]
    fn vleaf_interior<const R: bool>(&mut self, pos: &mut Position, r: usize, depth: i32, ply: usize, key: u64) -> bool {
        #[cfg(feature = "vleaf-stats")]
        bump(C_DEF_MAKE);
        self.make(pos, r);
        let won = self.attack_body_bb::<R>(pos, depth, ply, key);
        self.undo(pos);
        won
    }

    /// `note_reply_bb` for an answer r of p (the defender) that captures nothing, without the make: r, then the
    /// empty cells (r left out) of each window through r that holds 3 or more of p and none of the other once r is
    /// played, that is 2 or more of p now. In the same order, so the zone list is the same.
    pub(super) fn note_quiet_reply_bb(&mut self, pos: &mut Position, r: usize, p: u8) {
        #[cfg(feature = "vleaf-check")]
        let z0 = self.zone.len();
        let t = tables();
        let (a, b) = (t.cw_start[r] as usize, t.cw_start[r + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let w = w as usize;
            let (cd, ca) = pos.window_counts_bb(p, w);
            if cd >= 2 && ca == 0 {
                for &x in &t.win_cells[w] {
                    if x as usize != r && pos.board[x as usize] == EMPTY {
                        self.add(x as usize);
                    }
                }
            }
        }
        #[cfg(feature = "vleaf-check")]
        {
            // the cells `note_reply_bb` collects after the make, in order
            let mut real = Vec::new();
            self.make(pos, r);
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                let (cd, ca) = pos.window_counts_bb(p, w);
                if cd >= 3 && ca == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY {
                            real.push(x);
                        }
                    }
                }
            }
            self.undo(pos);
            let mut want: Vec<u16> = self.zone[..z0].to_vec();
            for x in real {
                if !want.contains(&x) {
                    want.push(x);
                }
            }
            if want != self.zone {
                #[cfg(feature = "vleaf-stats")]
                bump(C_CHECK_BAD);
                eprintln!("VLEAF MISMATCH reply note {}", cell_name(r));
            }
        }
    }

    /// The failure-table key (`fail_key`) of the position after p's stone at r (no capture) at `depth`.
    #[inline(always)]
    fn vleaf_key<const R: bool>(&self, pos: &Position, p: u8, r: usize, depth: i32) -> u64 {
        let z = &crate::bitboard::bb_tables().zk[p as usize * SIZE + r].0;
        let zs = tables().zside;
        if R {
            depth_key(pos.keys[0] ^ z[0] ^ zs ^ self.forbid_salt, depth)
        } else {
            let mut k = pos.keys[0] ^ z[0] ^ zs;
            for s in 1..8 {
                k = k.min(pos.keys[s] ^ z[s] ^ zs);
            }
            depth_key(k, depth)
        }
    }

    /// `note_window_cells_bb(c, p)` as it reads after the other colour's stone at r: the windows through r left out.
    fn note_window_cells_but_bb(&mut self, pos: &Position, c: usize, p: u8, r: usize) {
        let t = tables();
        let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let w = w as usize;
            let (cm, co) = pos.window_counts_bb(p, w);
            if cm >= 3 && co == 0 && !t.win_cells[w].iter().any(|&x| x as usize == r) {
                for &x in &t.win_cells[w] {
                    self.zone_add(x);
                }
            }
        }
    }

    /// `vleaf-check`: plays r and compares the child's first exits with the predictions (the stone order is left
    /// as it was: r captures nothing).
    #[cfg(feature = "vleaf-check")]
    fn vleaf_check<const R: bool>(&self, pos: &mut Position, r: usize, wm: Option<usize>, depth: i32) {
        let def = pos.to_move;
        let att = 3 - def;
        let four = pos.makes_four_bb(def, r);
        let key = self.vleaf_key::<R>(pos, def, r, depth);
        let caps4 = pos.captures[att as usize] == 4;
        self.make(pos, r);
        let mut bad = Vec::new();
        if pos.last_captured() != 0 {
            bad.push("captures");
        }
        if pos.winner != 0 {
            bad.push("winner");
        }
        let real_wm = if pos.bb_n4(att) { pos.first_five_cell_bb(att) } else { None };
        if real_wm != wm {
            bad.push("five cell");
        }
        if wm.is_none() && caps4 {
            bad.push("four captures, no five cell");
        }
        if pos.bb_n4(def) != four {
            bad.push("defender four");
        }
        if self.fail_key::<R>(pos, depth) != key {
            bad.push("key");
        }
        self.undo(pos);
        if !bad.is_empty() {
            #[cfg(feature = "vleaf-stats")]
            bump(C_CHECK_BAD);
            static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            if N.fetch_add(1, std::sync::atomic::Ordering::Relaxed) < 20 {
                eprintln!("VLEAF MISMATCH answer {} ({}) wm {:?} real {:?}", cell_name(r), bad.join(", "), wm, real_wm);
            }
        }
    }
}

/// `vleaf-stats`: a predicted child's exit (also counted as an answer).
#[cfg(feature = "vleaf")]
#[inline(always)]
fn vnote(record: bool, exit: u8) {
    #[cfg(feature = "vleaf-stats")]
    {
        bump(C_VIRT + exit as usize);
        note_answer(false, record, exit, false);
    }
    let _ = (record, exit);
}
