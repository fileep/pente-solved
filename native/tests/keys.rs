use pente_core::board::*;
use pente_core::play::Rng;
fn scratch(p: &Position) -> [u64; 8] {
    let t = tables();
    let mut k = [0u64; 8];
    for &c in &t.onboard { let c = c as usize; let v = p.board[c]; if v == 1 || v == 2 { for s in 0..8 { k[s] ^= t.z[v as usize * SIZE + t.sym[s][c] as usize]; } } }
    for pl in 1..=2usize { for j in 0..p.captures[pl] { for s in 0..8 { k[s] ^= t.zcap[pl*8 + j as usize] ^ t.zcap[pl*8 + j as usize + 1]; } } }
    // capture keys: xor of zcap[p*8+0] .. telescoping: initial state has no zcap; each capture xors old and new
    if p.move_count % 2 == 1 { for s in 0..8 { k[s] ^= t.zside; } }
    k
}
#[test]
fn keys_match_scratch() {
    let mut rng = Rng(7);
    for g in 0..200 {
        let mut p = Position::new(g % 2 == 0);
        while p.winner == 0 && p.move_count < 120 {
            let m = p.legal_moves(); let c = m[rng.below(m.len())];
            p.make(c);
            assert_eq!(p.keys, scratch(&p), "game {g} move {}", p.move_count);
            p.check_counters().unwrap();
            if rng.below(4) == 0 { p.undo(); assert_eq!(p.keys, scratch(&p)); p.make(c); }
        }
    }
}

#[test]
fn pattern_score_matches_move_score() {
    let tabs = pente_core::rollout::pattern_tables();
    let mut rng = Rng(11);
    for _ in 0..100 {
        let mut p = Position::new(true);
        while p.winner == 0 && p.move_count < 80 {
            for &c in &tables().onboard { let c = c as usize; if p.board[c] == EMPTY { for me in 1..=2u8 {
                let a = pente_core::eval::move_score(&p, c, me); let b = pente_core::rollout::pattern_move_score(&p, c, me, &tabs);
                assert!((a - b).abs() < 1e-6, "{} {a} {b}", cell_name(c)); } } }
            let m = p.legal_moves(); p.make(m[rng.below(m.len())]);
        }
    }
}
