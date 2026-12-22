use pente_core::board::*;
use std::collections::{HashMap, HashSet};
#[test]
#[ignore]
fn raw_positions_ply4() {
    let mut set3: Vec<Vec<usize>> = Vec::new();
    let mut seen3 = HashSet::new();
    let mut p = Position::new(true);
    p.make(CENTER);
    for a in p.legal_moves() { p.make(a); for b in p.legal_moves() { p.make(b); if seen3.insert(p.keys[0]) { set3.push(vec![CENTER, a, b]); } p.undo(); } p.undo(); }
    let mut groups: HashMap<u64, Vec<(u64, Vec<usize>)>> = HashMap::new();
    let mut raw = HashSet::new();
    for s in &set3 { let mut q = Position::from_moves(s, true).unwrap(); for c in q.legal_moves() { q.make(c);
        raw.insert(q.keys[0]);
        let e = groups.entry(q.canon_key()).or_default();
        if !e.iter().any(|x| x.0 == q.keys[0]) { let mut m = s.clone(); m.push(c); e.push((q.keys[0], m)); }
        q.undo(); } }
    let mut shown = 0;
    let tot: usize = groups.values().map(|v| v.len()).sum();
    println!("classes {} raw {} groupsum {}", groups.len(), raw.len(), tot);
    for (_, v) in &groups { if v.len() > 8 && shown < 1 { shown += 1; for (k, m) in v { let mut q = Position::from_moves(m, true).unwrap(); let b: Vec<String> = (0..q.n_stones).map(|i| cell_name(q.stones[i] as usize)).collect(); println!("{k:016x} {:?} stones {:?} mc {}", m.iter().map(|&c| cell_name(c)).collect::<Vec<_>>(), b, q.move_count); let _ = &mut q; } } }
}
