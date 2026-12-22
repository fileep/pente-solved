use pente_core::board::*;
use pente_core::search::*;
use pente_core::threat::Vcf;
use std::time::Instant;
#[test]
#[ignore]
fn prof() {
    let mv: Vec<usize> = "K10 L11 K13 M12 J11 L9 L12 N13 M10".split(' ').map(|x| parse_cell(x).unwrap()).collect();
    let mut pos = Position::from_moves(&mv, true).unwrap();
    let mut s = Searcher::new(18);
    let t0 = Instant::now();
    for _ in 0..1000 { let _ = s.root_moves(&pos, false); }
    println!("root_moves {:?}", t0.elapsed() / 1000);
    let t0 = Instant::now();
    for _ in 0..1000 { let mut v = Vcf::new(300); let _ = v.solve(&mut pos, 6); }
    println!("vcf {:?}", t0.elapsed() / 1000);
    let t0 = Instant::now();
    let mut n = 0;
    for _ in 0..1000 { n += s.probe(&mut pos, 1, 4000, 10).1; }
    println!("probe {:?} nodes {}", t0.elapsed() / 1000, n / 1000);
    let t0 = Instant::now();
    for _ in 0..1000 { let _ = Position::from_moves(&mv, true).unwrap(); }
    println!("from_moves {:?}", t0.elapsed() / 1000);
}
#[test]
#[ignore]
fn prof_tree() {
    use pente_core::tree::*;
    let mut tr = Tree::new(&[CENTER], true, TreeOpts::default()).unwrap();
    let mut s = Searcher::new(16);
    let (mut ts, mut te, mut ta, mut tb) = (0.0, 0.0, 0.0, 0.0);
    for _ in 0..1000 {
        let t0 = Instant::now();
        let b = tr.select_batch(1);
        ts += t0.elapsed().as_secs_f64();
        let Some((i, mut p)) = b.into_iter().next() else { break };
        let t0 = Instant::now();
        let o = tr.o.clone();
        let ex = expand_position(&mut s, &mut p, &o, if i == 0 { 12 } else { 6 });
        te += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        tr.attach(i, ex);
        ta += t0.elapsed().as_secs_f64();
        let t0 = Instant::now();
        tr.backup_values(i);
        tb += t0.elapsed().as_secs_f64();
    }
    println!("select {ts:.3} expand {te:.3} attach {ta:.3} backup {tb:.3} nodes {}", tr.nodes.len());
}
