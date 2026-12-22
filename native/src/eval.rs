//! Static evaluation: a linear function of features read off the incremental counters, so its weights can be fitted
//! to self-play results (`pente tune`). Scores are from the side to move, in hundredths of a "line unit".

use crate::board::*;

/// Number of evaluation features.
pub const NF: usize = 44;

/// Feature layout (all from the side to move, "me", against "op"):
///  0..4   my windows holding k = 1..4 of my stones and none of theirs
///  4..8   the same for the opponent
///  8..13  one-hot: my capture count 0..4
/// 13..18  one-hot: their capture count 0..4
/// 18..23  I can capture now (≥1 pair), one-hot by my capture count
/// 23..28  extra pairs I can capture beyond the first, by my capture count
/// 28..33  they can capture now (≥1 pair), by their capture count
/// 33..38  they can capture two or more, by their capture count
/// 38      they threaten five at more than one cell (I can block only one)
/// 39      my windows with exactly 3 stones that share an empty cell with another of my 3-windows (double threats)
/// 40      the same for the opponent
/// 41      my "open" threes: 3-windows whose two empty cells are both inside further 3-windows of mine
/// 42      the opponent's open threes
/// 43      bias (always 1; lets the fit absorb the side-to-move advantage)
pub fn features(pos: &Position, f: &mut [f32; NF]) {
    features_opt(pos, f, true)
}

/// `shapes`: compute the three-shape features (39..43), which cost more than the rest together.
pub fn features_opt(pos: &Position, f: &mut [f32; NF], shapes: bool) {
    *f = [0.0; NF];
    let me = pos.to_move as usize;
    let op = 3 - me;
    for k in 1..=4 {
        f[k - 1] = pos.kc[me][k] as f32;
        f[3 + k] = pos.kc[op][k] as f32;
    }
    let cm = pos.captures[me].min(4) as usize;
    let co = pos.captures[op].min(4) as usize;
    f[8 + cm] = 1.0;
    f[13 + co] = 1.0;
    let t_me = pos.capture_threats(me as u8);
    let t_op = pos.capture_threats(op as u8);
    if t_me > 0 {
        f[18 + cm] = 1.0;
        f[23 + cm] = (t_me - 1) as f32;
    }
    if t_op > 0 {
        f[28 + co] = 1.0;
        if t_op > 1 {
            f[33 + co] = 1.0;
        }
    }
    if pos.kc[op][4] > 1 {
        let mut v = Vec::with_capacity(8);
        pos.five_cells(op as u8, &mut v);
        if v.len() > 1 {
            f[38] = 1.0;
        }
    }
    if shapes {
        let (d_me, o_me) = three_shape(pos, me as u8);
        let (d_op, o_op) = three_shape(pos, op as u8);
        f[39] = d_me as f32;
        f[40] = d_op as f32;
        f[41] = o_me as f32;
        f[42] = o_op as f32;
    }
    f[43] = 1.0;
}

/// Cells completing a four for p: for each empty cell, how many of p's 3-windows contain it. Returns
/// (cells in two or more 3-windows of different directions or positions, open-three count).
fn three_shape(pos: &Position, p: u8) -> (i32, i32) {
    if pos.kc[p as usize][3] == 0 {
        return (0, 0);
    }
    let t = tables();
    let (mine, theirs) = (&pos.cnt[p as usize], &pos.cnt[3 - p as usize]);
    // small open-addressed counter over cells
    let mut cells: [u16; 64] = [0; 64];
    let mut hits: [u8; 64] = [0; 64];
    let mut n = 0usize;
    let mut wins: [u16; 64] = [0; 64];
    let mut nw = 0usize;
    for i in 0..pos.n_stones {
        let s = pos.stones[i] as usize;
        if pos.board[s] != p {
            continue;
        }
        let (a, b) = (t.cw_start[s] as usize, t.cw_start[s + 1] as usize);
        for &w in &t.cell_wins[a..b] {
            let wu = w as usize;
            if mine[wu] != 3 || theirs[wu] != 0 {
                continue;
            }
            // count each window once: only from its first own stone
            let first = t.win_cells[wu].iter().find(|&&c| pos.board[c as usize] == p).copied().unwrap_or(0);
            if first as usize != s {
                continue;
            }
            if nw < 64 {
                wins[nw] = w;
                nw += 1;
            }
            for &c in &t.win_cells[wu] {
                if pos.board[c as usize] != EMPTY {
                    continue;
                }
                match cells[..n].iter().position(|&x| x == c) {
                    Some(j) => hits[j] = hits[j].saturating_add(1),
                    None => {
                        if n < 64 {
                            cells[n] = c;
                            hits[n] = 1;
                            n += 1;
                        }
                    }
                }
            }
        }
    }
    let double = hits[..n].iter().filter(|&&h| h >= 2).count() as i32;
    // an open three: a 3-window whose both empty cells are each in another 3-window too (the shape _XXX_ gives
    // three overlapping 3-windows; a closed three gives one or two)
    let mut open = 0;
    for &w in &wins[..nw] {
        let mut both = true;
        for &c in &t.win_cells[w as usize] {
            if pos.board[c as usize] == EMPTY {
                let h = cells[..n].iter().position(|&x| x == c).map(|j| hits[j]).unwrap_or(0);
                if h < 2 {
                    both = false;
                }
            }
        }
        if both {
            open += 1;
        }
    }
    (double, open)
}

#[derive(Clone, Debug)]
pub struct Weights(pub [f32; NF]);

impl Default for Weights {
    /// The browser engine's hand-set evaluation (js/engine.js `evaluate`), written in this feature basis; replaced by
    /// fitted weights when `data/weights.json` exists at build time.
    fn default() -> Self {
        let wv = [0.0f32, 1.0, 7.0, 45.0, 420.0];
        let cape = [0.0f32, 90.0, 210.0, 400.0, 850.0, 0.0];
        let mut w = [0.0f32; NF];
        for k in 1..=4 {
            w[k - 1] = 1.15 * wv[k];
            w[3 + k] = -wv[k];
        }
        for c in 0..5 {
            w[8 + c] = cape[c];
            w[13 + c] = -cape[c];
            let g = cape[c + 1] - cape[c];
            let g = if c == 4 { 1500.0 } else { g };
            w[18 + c] = g * 0.55;
            w[23 + c] = g * 0.1;
            w[28 + c] = -g * 0.25;
            w[33 + c] = -g * 0.3;
        }
        Weights(w)
    }
}

impl Weights {
    pub fn from_json(s: &str) -> Option<Weights> {
        let start = s.find('[')?;
        let end = s[start..].find(']')? + start;
        let v: Vec<f32> = s[start + 1..end].split(',').filter_map(|x| x.trim().parse().ok()).collect();
        if v.len() != NF {
            return None;
        }
        let mut w = [0.0; NF];
        w.copy_from_slice(&v);
        Some(Weights(w))
    }
    pub fn to_json(&self) -> String {
        let v: Vec<String> = self.0.iter().map(|x| format!("{x:.3}")).collect();
        format!("{{\"nf\":{NF},\"w\":[{}]}}", v.join(","))
    }
}

/// The fitted weights compiled in (data/weights.json), else the defaults.
pub fn builtin_weights() -> Weights {
    const FITTED: &str = include_str!("../../data/weights.json");
    Weights::from_json(FITTED).unwrap_or_default()
}

#[inline]
pub fn evaluate(pos: &Position, w: &Weights) -> i32 {
    let mut f = [0.0f32; NF];
    let shapes = w.0[39] != 0.0 || w.0[40] != 0.0 || w.0[41] != 0.0 || w.0[42] != 0.0;
    features_opt(pos, &mut f, shapes);
    let mut s = 0.0f32;
    for i in 0..NF {
        s += f[i] * w.0[i];
    }
    s as i32
}

pub const CAPE: [i32; 6] = [0, 90, 210, 400, 850, 0];
pub const WV: [i32; 6] = [0, 1, 7, 45, 420, 0];

/// Heuristic value of playing c for `me` (move ordering, candidate selection, rollouts). Same as engine.js.
/// `noline` (A15 change 2 follow-on): the same value from the line words (`Position::move_key_bb`, four table reads,
/// no board reads), so the full make keeps no `line` scores; c must be empty.
#[inline]
pub fn move_score(pos: &Position, c: usize, me: u8) -> f64 {
    #[cfg(not(feature = "noline"))]
    return move_score_line(pos, c, me, pos.line[me as usize][c]);
    #[cfg(feature = "noline")]
    {
        debug_assert_eq!(pos.board[c], EMPTY, "move_score at an occupied cell");
        (pos.move_key_bb(me, c) >> 10) as f64
    }
}

/// `move_score` with its window part given: `line` is `pos.line[me][c]`, or `pos.line_fresh(me, c)` under
/// `Position::make_light` (which leaves `pos.line` stale). The rest reads only the board and the capture counts.
#[inline]
pub fn move_score_line(pos: &Position, c: usize, me: u8, line: i32) -> f64 {
    let opp = 3 - me;
    let b = &pos.board;
    let mut s = line as f64;
    let cap_me = pos.captures[me as usize] as usize;
    let cap_opp = pos.captures[opp as usize] as usize;
    let ci = c as isize;
    for d in DIRS8 {
        let b1 = b[(ci + d) as usize];
        let b2 = b[(ci + 2 * d) as usize];
        let b3 = b[(ci + 3 * d) as usize];
        if b1 == opp && b2 == opp {
            if b3 == me {
                s += if cap_me == 4 { 4_000_000.0 } else { 60.0 + (CAPE[cap_me + 1] - CAPE[cap_me]) as f64 };
            } else if b3 == EMPTY {
                s += 18.0 + 6.0 * cap_me as f64;
            }
        } else if b1 == me && b2 == me {
            if b3 == opp {
                s += if cap_opp == 4 { 900_000.0 } else { 40.0 + 0.8 * (CAPE[cap_opp + 1] - CAPE[cap_opp]) as f64 };
            }
        } else if b1 == me && b2 != me {
            let bm = b[(ci - d) as usize];
            if bm != me && ((bm == opp && b2 == EMPTY) || (bm == EMPTY && b2 == opp)) {
                s -= 25.0 + 8.0 * cap_opp as f64;
            }
        }
    }
    s
}
