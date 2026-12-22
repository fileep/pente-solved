//! hot-a4 (docs/lab/PLAN.md A4): `Vcf::attack` / `defend` without heap allocation per node. The same search,
//! move for move and node for node: move lists come from pools kept by the solver, and the line of the node at
//! ply k is written to `pv[k]` (a triangular line table) instead of being returned as a new `Vec`. Only the root's
//! line is copied out (`Vcf::root`). With hot-a6 the defender's captures that cannot stop the threat are counted,
//! not searched, as in `Vcf::defend`.

use super::*;

impl Vcf {
    #[inline]
    fn pv_reserve(&mut self, ply: usize) {
        while self.pv.len() <= ply + 1 {
            self.pv.push(Vec::with_capacity(32));
        }
    }

    /// pv[ply] = [m] + pv[ply + 1]
    #[inline]
    fn pv_join(&mut self, ply: usize, m: usize) {
        let (a, b) = self.pv.split_at_mut(ply + 1);
        let l = &mut a[ply];
        l.clear();
        l.push(m);
        l.extend_from_slice(&b[0]);
    }

    /// `note_reply` with no allocation (the same cells, added in the same order).
    fn note_reply_h(&mut self, pos: &mut Position, r: usize) {
        let def = pos.to_move;
        let att = 3 - def;
        self.add(r);
        let t = tables();
        let mut cells = [0usize; 17];
        let mut n = 1;
        cells[0] = r;
        for d in DIRS8 {
            let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
            if pos.board[c1] == att && pos.board[c2] == att && pos.board[c3] == def {
                cells[n] = c1;
                cells[n + 1] = c2;
                n += 2;
            }
        }
        self.make(pos, r);
        for &c in &cells[..n] {
            let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
            for &w in &t.cell_wins[a..b] {
                let w = w as usize;
                if pos.cnt[def as usize][w] >= 3 && pos.cnt[att as usize][w] == 0 {
                    for &x in &t.win_cells[w] {
                        if pos.board[x as usize] == EMPTY {
                            self.add(x as usize);
                        }
                    }
                }
            }
        }
        self.undo(pos);
    }

    /// `attack`, with the line left in `pv[ply]` on success.
    pub(super) fn attack_h(&mut self, pos: &mut Position, depth: i32, ply: usize) -> bool {
        self.nodes += 1;
        if self.nodes > self.limit {
            return false;
        }
        if pos.winner != 0 {
            return false;
        }
        self.pv_reserve(ply);
        let me = pos.to_move;
        let opp = 3 - me;
        if let Some(wm) = pos.winning_move(me) {
            if self.record {
                self.zone_push(wm as u16);
                self.zone_att.push(wm as u16);
                self.note_window_cells(pos, wm, me);
            }
            let l = &mut self.pv[ply];
            l.clear();
            l.push(wm);
            return true;
        }
        if depth <= 0 || pos.n4(opp) > 0 {
            return false;
        }
        let key = depth_key(pos.canon_key(), depth);
        if self.failed.contains(key) {
            return false;
        }
        let mut mv = self.pool16.pop().unwrap_or_default();
        mv.clear();
        four_moves(pos, me, &mut mv);
        let nf = mv.len();
        if self.capture_threats {
            let mut ex = self.pool16.pop().unwrap_or_default();
            ex.clear();
            if self.capture_opens || pos.captures[me as usize] >= 3 {
                pos.capture_moves(me, &mut ex);
            }
            if pos.captures[me as usize] >= 4 {
                capture_threat_moves(pos, me, &mut ex);
            }
            for &c in &ex {
                if !mv.contains(&c) {
                    mv.push(c);
                }
            }
            self.pool16.push(ex);
        }
        let light = self.light;
        let mut ms = self.poolms.pop().unwrap_or_default();
        ms.clear();
        ms.extend(mv.iter().enumerate().filter(|&(_, &c)| pos.is_legal(c as usize)).map(|(i, &c)| {
            let c = c as usize;
            let s = if light { move_score_line(pos, c, me, pos.line_fresh(me, c)) } else { move_score(pos, c, me) };
            (c as u16, s - c as f64 * 1e-6, i >= nf)
        }));
        self.pool16.push(mv);
        ms.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
        if !self.hint.is_empty() {
            // stable: the hinted cells first, in hint order, then the rest as scored (as in `attack`)
            let h = &self.hint;
            ms.sort_by_key(|x| h.iter().position(|&c| c == x.0).unwrap_or(usize::MAX));
        }
        // 0: every move failed (a complete failure), 1: found, 2: stopped at the node limit
        let mut how = 0u8;
        for i in 0..ms.len() {
            let (m, _, extra) = ms[i];
            let m = m as usize;
            let (zl, za, zd) = (self.zone.len(), self.zone_att.len(), self.zone_def.len());
            let cl = self.ct_used;
            self.make(pos, m);
            let r = self.defend_h(pos, depth - 1, ply + 1);
            self.undo(pos);
            if r {
                if self.record {
                    self.note_attacker_move(pos, m, me);
                    self.zone_att.push(m as u16);
                }
                if extra {
                    self.ct_used += 1;
                }
                self.pv_join(ply, m);
                how = 1;
                break;
            }
            self.zone_truncate(zl);
            self.zone_att.truncate(za);
            self.zone_def.truncate(zd);
            self.ct_used = cl;
            if self.nodes > self.limit {
                how = 2;
                break;
            }
        }
        self.poolms.push(ms);
        match how {
            1 => true,
            2 => false,
            _ => {
                self.failed.insert(key);
                false
            }
        }
    }

    /// `defend`, with the longest line (the first of the longest) left in `pv[ply]` on success.
    fn defend_h(&mut self, pos: &mut Position, depth: i32, ply: usize) -> bool {
        self.pv_reserve(ply);
        if pos.winner != 0 {
            self.pv[ply].clear();
            return true;
        }
        let me = pos.to_move; // defender
        let opp = 3 - me;
        if pos.winning_move(me).is_some() || !has_threat(pos, opp, self.capture_threats) {
            return false;
        }
        let mut mv = self.pool16.pop().unwrap_or_default();
        mv.clear();
        #[cfg(feature = "hot-a6")]
        let front = if self.record { usize::MAX } else { threat_answers_front(pos, self.capture_threats, &mut mv) };
        #[cfg(feature = "hot-a6")]
        if self.record {
            threat_answers(pos, self.capture_threats, &mut mv);
        }
        #[cfg(not(feature = "hot-a6"))]
        threat_answers(pos, self.capture_threats, &mut mv);
        let mut have = false;
        let mut ok = true;
        for i in 0..mv.len() {
            let r = mv[i] as usize;
            #[cfg(feature = "hot-a6")]
            if i >= front && have && trivial_answer(pos, r, &mv[..front], self.capture_threats) {
                // `attack` would count a node and find the attacker's win at once: a line of 2, not longer
                if !a6_check(pos, r, self.light) {
                    pos.a6_stone_order(r);
                }
                self.nodes += 1;
                if self.nodes > self.limit {
                    ok = false;
                    break;
                }
                continue;
            }
            self.make(pos, r);
            let got = self.attack_h(pos, depth, ply + 1);
            self.undo(pos);
            if !got {
                ok = false;
                break;
            }
            if self.record {
                self.note_reply_h(pos, r);
                self.zone_def.push(r as u16);
            }
            if !have || self.pv[ply + 1].len() + 1 > self.pv[ply].len() {
                self.pv_join(ply, r);
                have = true;
            }
        }
        self.pool16.push(mv);
        if !ok {
            return false;
        }
        if self.record {
            self.note_defender_node(pos, opp);
        }
        have
    }
}
