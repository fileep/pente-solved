//! The 8 symmetries: bijections fixing K10, a group, directions to directions, the step table fact the Lean
//! symmetry lemma needs, and the executable form of that lemma on threat-dense positions.
use certcheck::rules::*;
use certcheck::sym::*;

#[test]
fn bijections_fixing_the_centre() {
    for s in 0..8u8 {
        let mut seen = [false; NCELLS];
        for c in 0..NCELLS as u16 {
            let i = sym_cell(s, c) as usize;
            assert!(i < NCELLS);
            assert!(!seen[i], "symmetry {s} is not injective");
            seen[i] = true;
        }
        assert_eq!(sym_cell(s, CENTER), CENTER);
    }
    // the table of cert-format.md: (x, y) -> image
    let img = |s: u8, x: i32, y: i32| sym_xy(s, x, y);
    assert_eq!(img(0, 2, 5), (2, 5));
    assert_eq!(img(1, 2, 5), (18 - 5, 2));
    assert_eq!(img(2, 2, 5), (16, 13));
    assert_eq!(img(3, 2, 5), (5, 16));
    assert_eq!(img(4, 2, 5), (16, 5));
    assert_eq!(img(5, 2, 5), (13, 16));
    assert_eq!(img(6, 2, 5), (2, 13));
    assert_eq!(img(7, 2, 5), (5, 2));
}

#[test]
fn a_group() {
    for a in 0..8u8 {
        for b in 0..8u8 {
            let t = sym_compose(a, b);
            for c in 0..NCELLS as u16 {
                assert_eq!(sym_cell(t, c), sym_cell(a, sym_cell(b, c)));
            }
        }
        let i = sym_inv(a);
        for c in 0..NCELLS as u16 {
            assert_eq!(sym_cell(i, sym_cell(a, c)), c);
        }
    }
}

#[test]
fn directions_map_to_directions_and_axes_to_axes() {
    for s in 0..8u8 {
        let mut seen = [false; 8];
        for d in 0..8 {
            let e = sym_dir(s, d);
            assert!(!seen[e]);
            seen[e] = true;
        }
        for a in 0..4 {
            assert_eq!(sym_dir(s, 2 * a) ^ 1, sym_dir(s, 2 * a + 1), "symmetry {s} axis {a}");
        }
    }
}

#[test]
fn step_commutes_with_every_symmetry() {
    // step (symCell s c) (symDir s d) = (step c d).map (symCell s), for all s, c, d (the table fact)
    for s in 0..8u8 {
        for c in 0..NCELLS as u16 {
            for d in 0..8 {
                assert_eq!(step(sym_cell(s, c), sym_dir(s, d)), step(c, d).map(|e| sym_cell(s, e)), "s {s} c {c} d {d}");
            }
        }
    }
}

fn sym_pos(s: u8, p: &Pos) -> Pos {
    let mut q = p.clone();
    for c in 0..NCELLS as u16 {
        q.cells[sym_cell(s, c) as usize] = p.cells[c as usize];
    }
    q
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// Threat-dense games on the checker's rules: captures preferred, then moves next to stones; winning moves are
/// skipped (so fours, capture threats and capture counts pile up), and some games start near an edge.
fn positions(games: usize, seed: u64) -> Vec<Pos> {
    let mut rng = Rng(seed);
    let mut out = vec![empty_pos()];
    for g in 0..games {
        let mut p = play(&empty_pos(), CENTER);
        if g % 3 == 0 {
            // an edge game: a few stones by the border first
            for _ in 0..6 {
                let edge: Vec<u16> = (0..NCELLS as u16).filter(|&c| p.cells[c as usize] == EMPTY && { let (x, y) = (c % 19, c / 19); x < 3 || y < 3 || x > 15 || y > 15 }).collect();
                let m = edge[rng.below(edge.len())];
                if wins_at(&p, p.to_move, m) {
                    break;
                }
                p = play(&p, m);
            }
        }
        for _ in 0..120 {
            let me = p.to_move;
            let empties: Vec<u16> = (0..NCELLS as u16).filter(|&c| p.cells[c as usize] == EMPTY).collect();
            let quiet: Vec<u16> = empties.iter().copied().filter(|&c| !wins_at(&p, me, c)).collect();
            if quiet.is_empty() {
                break;
            }
            let caps: Vec<u16> = quiet.iter().copied().filter(|&c| count_caps(&p, c, me) > 0).collect();
            let near: Vec<u16> = quiet.iter().copied().filter(|&c| (0..8).any(|d| matches!(step(c, d), Some(e) if p.cells[e as usize] != EMPTY))).collect();
            let r = rng.below(4);
            let m = if r < 2 && !caps.is_empty() { caps[rng.below(caps.len())] } else if r < 3 && !near.is_empty() { near[rng.below(near.len())] } else { quiet[rng.below(quiet.len())] };
            p = play(&p, m);
            if rng.below(6) == 0 {
                out.push(p.clone());
            }
        }
    }
    out
}

#[test]
fn play_commutes_with_symmetry() {
    // play (sigma P) (sigma m) == sigma (play P m), and legal / wins_at are invariant (the executable sym lemma)
    let ps = positions(60, 0x9E37_79B9_7F4A_7C15);
    let mut checked = 0u64;
    let mut wins = 0u64;
    let mut caps = 0u64;
    let maps: Vec<Vec<u16>> = (0..8u8).map(|s| (0..NCELLS as u16).map(|c| sym_cell(s, c)).collect()).collect();
    for p in &ps {
        let sps: Vec<Pos> = (0..8u8).map(|s| sym_pos(s, p)).collect();
        for m in 0..NCELLS as u16 {
            if p.cells[m as usize] != EMPTY {
                continue;
            }
            let base = play(p, m);
            let w = wins_at(p, p.to_move, m);
            wins += w as u64;
            caps += (base.cap1 + base.cap2 > p.cap1 + p.cap2) as u64;
            for s in 1..8u8 {
                let sp = &sps[s as usize];
                let sm = maps[s as usize][m as usize];
                assert_eq!(legal(sp, sm), legal(p, m));
                assert_eq!(wins_at(sp, sp.to_move, sm), w);
                // play (sigma P) (sigma m) == sigma (play P m), compared cell by cell through the map
                let q = play(sp, sm);
                assert!(q.cap1 == base.cap1 && q.cap2 == base.cap2 && q.to_move == base.to_move, "s {s} m {m}");
                for c in 0..NCELLS {
                    assert_eq!(q.cells[maps[s as usize][c] as usize], base.cells[c], "s {s} m {m} c {c}");
                }
                checked += 1;
            }
        }
    }
    println!("{} positions, {checked} symmetric plays, {wins} winning moves, {caps} capturing moves", ps.len());
    assert!(wins > 1000 && caps > 1000, "the generator must produce threats: wins {wins}, captures {caps}");
}
