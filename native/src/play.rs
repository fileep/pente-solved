//! Difficulty levels, move choice and engine games.

use crate::board::*;
use crate::eval::move_score;
use crate::search::*;
use crate::threat::Vcf;

#[derive(Clone, Debug)]
pub struct Level {
    pub name: &'static str,
    pub depth: i32,
    pub nodes: u64,
    pub multi_pv: usize,
    pub temp: f64,
    pub slip: f64,
    pub beam: usize,
    pub q_max: i32,
    pub vcf: i32,
}

const fn lv(name: &'static str, depth: i32, nodes: u64, multi_pv: usize, temp: f64, slip: f64, beam: usize, q_max: i32, vcf: i32) -> Level {
    Level { name, depth, nodes, multi_pv, temp, slip, beam, q_max, vcf }
}

/// The browser engine's levels (js/engine.js LEVELS), same order.
pub const LEVELS: [Level; 21] = [
    lv("-", 1, 1, 1, 0.0, 0.0, 1, 0, 0),
    lv("Beginner", 1, 3_000, 10, 260.0, 0.40, 8, 0, 0),
    lv("Beginner", 1, 3_000, 8, 150.0, 0.25, 8, 0, 0),
    lv("Novice", 1, 5_000, 8, 90.0, 0.15, 8, 2, 0),
    lv("Novice", 2, 8_000, 8, 70.0, 0.12, 8, 2, 0),
    lv("Casual", 2, 12_000, 6, 45.0, 0.08, 8, 4, 0),
    lv("Casual", 3, 20_000, 6, 32.0, 0.06, 8, 4, 0),
    lv("Casual", 3, 30_000, 5, 22.0, 0.04, 9, 6, 0),
    lv("Intermediate", 4, 40_000, 5, 15.0, 0.03, 9, 6, 0),
    lv("Intermediate", 4, 60_000, 4, 10.0, 0.02, 10, 6, 0),
    lv("Intermediate", 5, 80_000, 4, 7.0, 0.01, 10, 8, 0),
    lv("Intermediate", 5, 120_000, 3, 5.0, 0.0, 11, 8, 0),
    lv("Advanced", 6, 180_000, 3, 3.0, 0.0, 11, 8, 0),
    lv("Advanced", 6, 250_000, 2, 2.0, 0.0, 12, 8, 6),
    lv("Advanced", 7, 350_000, 2, 1.0, 0.0, 12, 10, 8),
    lv("Advanced", 8, 500_000, 1, 0.0, 0.0, 12, 10, 8),
    lv("Expert", 9, 800_000, 1, 0.0, 0.0, 13, 10, 10),
    lv("Expert", 10, 1_200_000, 1, 0.0, 0.0, 14, 12, 10),
    lv("Expert", 11, 2_000_000, 1, 0.0, 0.0, 14, 12, 12),
    lv("Expert", 12, 3_500_000, 1, 0.0, 0.0, 15, 12, 12),
    lv("Expert", 14, 6_000_000, 1, 0.0, 0.0, 16, 14, 14),
];

pub struct Rng(pub u64);
impl Rng {
    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    #[inline]
    pub fn f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 / (1u64 << 53) as f64
    }
    #[inline]
    pub fn below(&mut self, n: usize) -> usize {
        ((self.next_u64() >> 32) * n as u64 >> 32) as usize
    }
}

#[derive(Clone, Debug)]
pub enum Player {
    Random,
    Greedy,
    Level(usize),
    /// a custom search: nodes, beam, radius, lmr, vcf depth
    Custom { nodes: u64, beam: usize, radius: usize, lmr: bool, vcf: i32, temp: f64 },
}

pub struct Choice {
    pub mv: usize,
    pub score: i32,
    pub reason: &'static str,
    pub depth: i32,
    pub nodes: u64,
    pub pv: Vec<usize>,
}
impl Choice {
    fn simple(mv: usize, score: i32, reason: &'static str) -> Choice {
        Choice { mv, score, reason, depth: 0, nodes: 0, pv: vec![mv] }
    }
}

/// A level's move: win in one, VCF, a "slip" (a plausible unread move), else a search with softmax noise.
pub fn choose(s: &mut Searcher, pos: &mut Position, player: &Player, rng: &mut Rng) -> Choice {
    let me = pos.to_move;
    if let Some(w) = pos.winning_move(me) {
        return Choice::simple(w, WIN - 1, "win");
    }
    match player {
        Player::Random => {
            let m = pos.legal_moves();
            Choice::simple(m[rng.below(m.len())], 0, "random")
        }
        Player::Greedy => {
            let mut best = (f64::MIN, 0);
            for c in pos.legal_moves() {
                let v = move_score(pos, c, me) + rng.f64();
                if v > best.0 {
                    best = (v, c);
                }
            }
            Choice::simple(best.1, 0, "greedy")
        }
        Player::Level(lv) => {
            let lvl = (*lv).clamp(1, 20);
            let l = &LEVELS[lvl];
            if l.vcf > 0 {
                let mut v = Vcf::new(60_000);
                if let Some(line) = v.solve(pos, l.vcf) {
                    return Choice { mv: line[0], score: WIN - line.len() as i32, reason: "vcf", depth: 0, nodes: v.nodes, pv: line.clone() };
                }
            }
            if l.slip > 0.0 && rng.f64() < l.slip && pos.n4(3 - me) == 0 {
                let mut c = s.root_moves(pos, false);
                c.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap());
                c.truncate(6);
                if !c.is_empty() {
                    return Choice::simple(c[rng.below(c.len())].0, 0, "slip");
                }
            }
            let o = Opts {
                max_depth: l.depth,
                max_nodes: l.nodes,
                beam: l.beam,
                min_beam: l.beam.min(6),
                multi_pv: l.multi_pv,
                q_max: l.q_max,
                // late-move reductions from level 8 up: deeper reading for the same node budget
                lmr: lvl >= 8,
                ..Default::default()
            };
            let r = s.search(pos, &o);
            pick(&r, l.temp, rng)
        }
        Player::Custom { nodes, beam, radius, lmr, vcf, temp } => {
            if *vcf > 0 {
                let mut v = Vcf::new(100_000);
                if let Some(line) = v.solve(pos, *vcf) {
                    return Choice { mv: line[0], score: WIN - line.len() as i32, reason: "vcf", depth: 0, nodes: v.nodes, pv: line.clone() };
                }
            }
            let o = Opts {
                max_nodes: *nodes,
                beam: *beam,
                min_beam: (*beam).min(6),
                radius: *radius,
                lmr: *lmr,
                multi_pv: if *temp > 0.0 { 4 } else { 1 },
                q_max: 12,
                ..Default::default()
            };
            let r = s.search(pos, &o);
            pick(&r, *temp, rng)
        }
    }
}

fn pick(r: &Result, temp: f64, rng: &mut Rng) -> Choice {
    let mut pick = &r.lines[0];
    if temp > 0.0 && r.lines.len() > 1 {
        let best = r.lines[0].score as f64;
        let ws: Vec<f64> = r
            .lines
            .iter()
            .map(|l| {
                if l.score.abs() > WIN_BOUND && (l.score as f64) < best {
                    0.0
                } else {
                    (((l.score as f64).max(best - 20.0 * temp) - best) / temp).exp()
                }
            })
            .collect();
        let tot: f64 = ws.iter().sum();
        let mut x = rng.f64() * tot;
        for (i, w) in ws.iter().enumerate() {
            x -= w;
            if x <= 0.0 {
                pick = &r.lines[i];
                break;
            }
        }
    }
    Choice { mv: pick.mv, score: pick.score, reason: "search", depth: r.depth, nodes: r.nodes, pv: pick.pv.clone() }
}

pub struct GameRecord {
    pub moves: Vec<usize>,
    pub winner: u8,
    pub reason: u8,
    /// engine score after each move, from Player 1's side, when known
    pub scores: Vec<i32>,
}

/// Plays one game from `opening` between p1 and p2.
pub fn play_game(p1: &Player, p2: &Player, opening: &[usize], tournament: bool, seed: u64, tt_bits: u32, max_moves: usize) -> GameRecord {
    let mut pos = Position::from_moves(opening, tournament).expect("legal opening");
    let mut s1 = Searcher::new(tt_bits);
    let mut s2 = Searcher::new(tt_bits);
    let mut rng = Rng(seed);
    let mut scores = Vec::new();
    while pos.winner == 0 && !pos.is_full() && pos.move_count < max_moves {
        let me = pos.to_move;
        let (s, p) = if me == 1 { (&mut s1, p1) } else { (&mut s2, p2) };
        let c = choose(s, &mut pos, p, &mut rng);
        scores.push(if me == 1 { c.score } else { -c.score });
        pos.make(c.mv);
    }
    GameRecord { moves: pos.moves(), winner: pos.winner, reason: pos.win_reason, scores }
}

/// Fits Bradley-Terry ratings (Elo scale) to pairwise results; each pair also gets one virtual draw for stability.
/// `games[(i, j)] = (score_i, n)`. Anchors `anchor` at 0.
pub fn fit_elo(n: usize, games: &[(usize, usize, f64, f64)], anchor: usize) -> Vec<f64> {
    let mut r = vec![0.0f64; n];
    for _ in 0..4000 {
        let mut grad = vec![0.0f64; n];
        let mut hess = vec![1e-9f64; n];
        for &(i, j, si, cnt) in games {
            let (s, c) = (si + 0.5, cnt + 1.0);
            let p = 1.0 / (1.0 + 10f64.powf((r[j] - r[i]) / 400.0));
            grad[i] += s - c * p;
            grad[j] -= s - c * p;
            let h = c * p * (1.0 - p);
            hess[i] += h;
            hess[j] += h;
        }
        let mut mx = 0.0f64;
        for k in 0..n {
            let step = 400.0 / std::f64::consts::LN_10 * grad[k] / hess[k];
            r[k] += step.clamp(-100.0, 100.0);
            mx = mx.max(step.abs());
        }
        if mx < 1e-4 {
            break;
        }
    }
    let a = r[anchor];
    r.iter().map(|x| x - a).collect()
}
