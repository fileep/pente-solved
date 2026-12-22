//! Portfolio ordering of the attacker's candidates at tree OR nodes (src/order.rs; strategy 2026-11-30, item 1):
//! the flags off give the generator's list unchanged, the order is deterministic on one thread, the book
//! matches exactly, under symmetry, across move orders and by wildcard, table-proven candidates come first, the
//! known winners of the main line come early, and trees grown with the portfolio stay sound.
//!
//! cargo test --release --test order -- --test-threads=2 --nocapture
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::order::*;
use pente_core::play::Rng;
use pente_core::prove::ProveOpts;
use pente_core::ptree::*;
use pente_core::threat::*;
use std::sync::atomic::AtomicBool;
use std::sync::{Arc, Mutex};

/// Tests that change the process-wide options (`set_for_test`), or rely on them being off, hold this.
static GLOBAL: Mutex<()> = Mutex::new(());

fn global() -> std::sync::MutexGuard<'static, ()> {
    GLOBAL.lock().unwrap_or_else(|e| e.into_inner())
}

fn mvs(s: &str) -> Vec<usize> {
    s.split_whitespace().map(|x| parse_cell(x).unwrap_or_else(|| panic!("bad cell {x}"))).collect()
}

fn pos(s: &str) -> Position {
    Position::from_moves(&mvs(s), false).unwrap()
}

fn cell(s: &str) -> u16 {
    parse_cell(s).unwrap() as u16
}

fn names(v: &[u16]) -> String {
    v.iter().map(|&m| cell_name(m as usize)).collect::<Vec<_>>().join(" ")
}

fn job() -> ProveOpts {
    TreeOpts::default().job
}

fn quiet(o: OrderOpts) -> OrderOpts {
    OrderOpts { log: false, ..o }
}

fn portfolio_opts(probe: usize) -> OrderOpts {
    quiet(OrderOpts { portfolio: true, probe, ..OrderOpts::default() })
}

fn book(text: &str) -> Option<Arc<Book>> {
    Some(Arc::new(Book::parse(text).unwrap()))
}

fn child_key(p: &Position, m: u16) -> u64 {
    let mut q = p.clone();
    q.make(m as usize);
    q.canon_key()
}

/// `gen_cands` as it was before the portfolio (master 28ad021), verbatim.
fn old_gen_cands(tt: &Table, pos: &Position, att: u8, job: &ProveOpts, width: usize, engine: bool) -> Vec<u16> {
    let mut o = job.clone();
    o.attacker_width = width.max(1);
    o.widen_step = 0;
    o.root_moves.clear();
    if engine {
        o.engine_plies = o.engine_plies.max(2);
    }
    let mut d = Dfpn::new(tt, att, o);
    let mut q = pos.clone();
    d.root_replies(&mut q)
}

/// Free-rule positions from random play (no game over, no immediate win for the side to move), 8 to 25 moves.
fn random_positions(n: usize, seed: u64) -> Vec<Position> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for g in 0..500 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 8 + (g % 18) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        if p.winner != 0 || p.winning_move(p.to_move).is_some() {
            continue;
        }
        out.push(p);
    }
    out
}

/// Main-line positions with Player 1 to move.
const MAIN: [&str; 8] = [
    "K10 J11",
    "K10 J11 H10 J10",
    "K10 J11 H10 J10 J9 K8",
    "K10 J11 H10 J10 J9 G11",
    "K10 J11 H10 J10 J9 K8 J12 G11",
    "K10 J11 H10 J10 J9 K8 J12 G11 K12 H12",
    "K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10",
    "K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10 J13 H10",
];

/// Without `--or-portfolio` and `--book`, `gen_cands` gives the generator's list exactly, on 20 positions (and
/// with `--or-engine` on 4 of them).
#[test]
fn flags_off_give_the_identical_list() {
    let _g = global();
    set_for_test(OrderOpts::default());
    let mut ps: Vec<Position> = MAIN.iter().map(|s| pos(s)).collect();
    ps.extend(random_positions(12, 777));
    assert_eq!(ps.len(), 20);
    let j = job();
    for (k, p) in ps.iter().enumerate() {
        let att = p.to_move;
        for engine in [false, true] {
            if engine && k % 5 != 0 {
                continue;
            }
            for width in [24, 48] {
                let old = old_gen_cands(&Table::with_bytes(8 << 20), p, att, &j, width, engine);
                let now = gen_cands(&Table::with_bytes(8 << 20), p, att, &j, width, engine);
                let with = order_cands_with(&Table::with_bytes(8 << 20), p, att, &j, width, engine, &OrderOpts::default());
                assert!(!old.is_empty());
                assert_eq!(old, now, "position {k} width {width} engine {engine}");
                assert_eq!(old, with, "position {k} width {width} engine {engine}");
            }
        }
    }
}

/// On one thread the order (and every probe's result) is a function of the position and the table: two runs
/// from fresh tables agree, and so do two trees grown with the portfolio.
#[test]
fn deterministic_on_one_thread() {
    let j = job();
    let o = OrderOpts { book: book("K10 J11 H10 J10 => K9"), ..portfolio_opts(6) };
    for s in ["K10 J11 H10 J10", "K10 J11 H10 J10 J9 G11", "K10 J11 H10 L10"] {
        let p = pos(s);
        let a = portfolio(&Table::with_bytes(32 << 20), &p, 1, &j, 24, true, &o);
        let b = portfolio(&Table::with_bytes(32 << 20), &p, 1, &j, 24, true, &o);
        println!("{s}: {}; probes {:?}", names(&a.order), a.probes.iter().map(|(m, c, k)| format!("{} {c:?} {k}", cell_name(*m as usize))).collect::<Vec<_>>());
        assert_eq!(a.order, b.order, "{s}");
        assert_eq!(a.probes, b.probes, "{s}");
        assert_eq!(a.probes.len(), 6, "{s}");
        assert!(a.order.len() <= 24);
    }
    let _g = global();
    set_for_test(OrderOpts { book: None, ..portfolio_opts(4) });
    let mut expanded = 0;
    let shape = |t: &Tree| t.nodes.iter().map(|n| (n.parent, n.mv, n.pn, n.dn, n.how, n.cands.clone(), n.children.clone())).collect::<Vec<_>>();
    for p in random_positions(3, 4242) {
        let grow = || {
            let o = TreeOpts { job_nodes: 300, ..Default::default() };
            let m = Mutex::new(Tree::new(&p.moves(), false, p.to_move, o).unwrap());
            let stop = AtomicBool::new(false);
            run(&m, &Table::with_bytes(32 << 20), 1, &Ctl { stop: &stop, max_jobs: 40, log: &|_s: &str| {} });
            m.into_inner().unwrap()
        };
        let (a, b) = (grow(), grow());
        a.validate().unwrap();
        expanded += a.nodes.iter().filter(|n| n.or && n.state == State::Expanded).count();
        assert_eq!(shape(&a), shape(&b));
    }
    set_for_test(OrderOpts::default());
    assert!(expanded >= 2, "only {expanded} OR nodes expanded");
}

/// The book: an exact line matches its own position, every symmetric image of it (the hint mapped through the
/// two positions' symmetries) and other move orders reaching it; a wildcard line matches the move list cell by
/// cell; illegal hints are dropped, and the side to move must agree.
#[test]
fn book_matches_exact_symmetric_transposed_and_wildcard() {
    // exact
    let b = Book::parse("# comment\nK10 J11 => H10   # trailing comment\n\nK10 J11 H10 J10 J9 K8 J12 G11 => K12\nK10 J11 H10 * => J9 J10\n").unwrap();
    assert_eq!(b.len(), 3);
    let p = pos("K10 J11");
    assert_eq!(b.hints(&p), vec![cell("H10")]);
    // symmetric: every image of K10 J11 gets the image of H10 (up to the position's own symmetries)
    let want = child_key(&p, cell("H10"));
    let t = tables();
    for s in 0..8 {
        let img: Vec<usize> = mvs("K10 J11").iter().map(|&c| t.sym[s][c] as usize).collect();
        let q = Position::from_moves(&img, false).unwrap();
        let h = b.hints(&q);
        assert_eq!(h.len(), 1, "symmetry {s}");
        assert_eq!(child_key(&q, h[0]), want, "symmetry {s}: hint {}", names(&h));
    }
    // transposed: G11 J12 K8 reaches the position of K8 J12 G11 (both capture the same pairs)
    let a = pos("K10 J11 H10 J10 J9 K8 J12 G11");
    let c = pos("K10 J11 H10 J10 J9 G11 J12 K8");
    assert_eq!(a.canon_key(), c.canon_key());
    assert_eq!(b.hints(&a), vec![cell("K12")]);
    assert_eq!(b.hints(&c), vec![cell("K12")]);
    // wildcard: equal length, cell by cell; an occupied hint is dropped
    assert_eq!(b.hints(&pos("K10 J11 H10 J10")), vec![cell("J9")]);
    assert_eq!(b.hints(&pos("K10 J11 H10 L10")), vec![cell("J9"), cell("J10")]);
    assert_eq!(b.hints(&pos("K10 J11 H10 J9")), vec![cell("J10")]);
    assert!(b.hints(&pos("K10 J11 H11 J10")).is_empty());
    assert!(b.hints(&pos("K10 J11 H10")).is_empty());
    assert!(b.hints(&pos("K10 J11 H10 J10 J9")).is_empty());
    // the side to move must agree
    let mut f = pos("K10 J11");
    flip_side(&mut f);
    assert!(b.hints(&f).is_empty());
    // also for a wildcard line (a position under a pass keeps its move list but not its side to move)
    let mut f = pos("K10 J11 H10 L10");
    flip_side(&mut f);
    assert!(b.hints(&f).is_empty());
    // bad lines are refused
    assert!(Book::parse("K10 J11 H10").is_err());
    assert!(Book::parse("K10 Z11 => H10").is_err());
    assert!(Book::parse("K10 J11 =>").is_err());
}

/// data/book-main.txt: every line is a legal free-rule line with Player 1 to move, every hint is legal there and
/// comes back from `hints`, and the J-mirror lines hold the main line's mirrored positions.
#[test]
fn main_book_is_legal() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../data/book-main.txt");
    let text = std::fs::read_to_string(path).unwrap();
    let b = Book::load(path).unwrap();
    let mut n = 0;
    for l in text.lines() {
        let l = l.split('#').next().unwrap().trim();
        if l.is_empty() {
            continue;
        }
        let (lhs, rhs) = l.split_once("=>").unwrap();
        let p = Position::from_moves(&mvs(lhs), false).unwrap_or_else(|e| panic!("{l}: {e}"));
        assert_eq!(p.to_move, 1, "{l}");
        let want: Vec<u16> = mvs(rhs).into_iter().map(|c| c as u16).collect();
        for &h in &want {
            assert!(p.is_legal(h as usize), "{l}: {} illegal", cell_name(h as usize));
        }
        let got = b.hints(&p);
        assert!(want.iter().all(|h| got.contains(h)), "{l}: got {}", names(&got));
        n += 1;
    }
    assert_eq!(n, b.len());
    assert_eq!(n, 14);
    // the mirror lines are the J-mirror (column x -> 16 - x) of the main line's last four, stone for stone
    let mirror = |c: usize| idx((16 - col_of(c)) as usize, row_of(c) as usize);
    let stones = |p: &Position| {
        let mut v: Vec<(usize, u8)> = t_on().into_iter().filter(|&c| p.board[c] == 1 || p.board[c] == 2).map(|c| (c, p.board[c])).collect();
        v.sort();
        v
    };
    for (main, mir) in [
        ("K10 J11 H10 J10 J9 K8 J12 G11", "K10 J11 H10 J10 J9 H8 J12 L11"),
        ("K10 J11 H10 J10 J9 K8 J12 G11 K12 H12", "K10 J11 H10 J10 J9 H8 J12 L11 H12 K12"),
        ("K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10", "K10 J11 H10 J10 J9 H8 J12 L11 H12 K12 G12 M10"),
        ("K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10 J13 H10", "K10 J11 H10 J10 J9 H8 J12 L11 H12 K12 G12 M10 J13 K10"),
    ] {
        let (a, m) = (pos(main), pos(mir));
        let mut want: Vec<(usize, u8)> = stones(&a).into_iter().map(|(c, s)| (mirror(c), s)).collect();
        want.sort();
        assert_eq!(stones(&m), want, "{mir}");
        assert_eq!((a.captures, a.to_move), (m.captures, m.to_move), "{mir}");
        let (ha, hm) = (b.hints(&a), b.hints(&m));
        assert_eq!(hm.iter().map(|&h| h as usize).collect::<Vec<_>>(), ha.iter().map(|&h| mirror(h as usize)).collect::<Vec<_>>(), "{mir}");
    }
}

fn t_on() -> Vec<usize> {
    tables().onboard.iter().map(|&c| c as usize).collect()
}

/// A candidate whose position the table proves comes first (after the book), with or without the portfolio.
#[test]
fn table_proven_candidate_comes_first() {
    let j = job();
    let p = pos("K10 J11 H10 J10");
    let base = base_cands(&Table::with_bytes(8 << 20), &p, 1, &j, 24, false);
    let m = base[5];
    let tt = Table::with_bytes(8 << 20);
    let mut q = p.clone();
    q.make(m as usize);
    put_proof(&tt, &q, 1, NOMOVE);
    for o in [portfolio_opts(0), portfolio_opts(3)] {
        let r = portfolio(&tt, &p, 1, &j, 24, false, &o);
        assert_eq!(r.order[0], m, "{}", names(&r.order));
        assert_eq!(r.table, vec![m]);
        assert!(r.probes.iter().all(|x| x.0 != m), "a table-proven candidate is not probed");
    }
    // the book first, then the table
    let o = quiet(OrderOpts { book: book("K10 J11 H10 J10 => J9"), ..OrderOpts::default() });
    let r = portfolio(&tt, &p, 1, &j, 24, false, &o);
    assert_eq!(&r.order[..2], &[cell("J9"), m], "{}", names(&r.order));
    // the book alone keeps the generator's list behind it
    let rest: Vec<u16> = base.iter().copied().filter(|&c| c != m && c != cell("J9")).collect();
    assert_eq!(&r.order[2..], &rest[..r.order.len() - 2]);
}

/// The portfolio's lists hold legal moves without duplicates (by the child's canonical key), cut to the width;
/// moves after which the defender wins at once go last; the probe classes follow their costs.
#[test]
fn portfolio_lists_are_clean() {
    let j = job();
    let mut ps: Vec<Position> = random_positions(10, 31337);
    ps.push(pos("K10 J11 H10 J10 J9 K8 J12 G11"));
    for p in &ps {
        let att = p.to_move;
        let tt = Table::with_bytes(16 << 20);
        let r = portfolio(&tt, p, att, &j, 16, true, &portfolio_opts(4));
        assert!(!r.order.is_empty() && r.order.len() <= 16);
        let keys: Vec<u64> = r.order.iter().map(|&m| child_key(p, m)).collect();
        for (k, &m) in r.order.iter().enumerate() {
            assert!(p.is_legal(m as usize));
            assert!(!keys[..k].contains(&keys[k]), "duplicate {}", cell_name(m as usize));
        }
        let lost: Vec<bool> = r.order.iter().map(|&m| matches!(prior(&tt, &{ let mut q = p.clone(); q.make(m as usize); q }, att, 10), Prior::Disproved)).collect();
        if let Some(f) = lost.iter().position(|&l| l) {
            assert!(lost[f..].iter().all(|&l| l), "a losing move before a live one: {}", names(&r.order));
        }
        for &(m, c, calls) in &r.probes {
            match c {
                Class::Forcing => assert!(calls <= FORCING_CALLS),
                Class::QuietOk(pc) => assert!(pc > FORCING_CALLS && (calls == 0 || calls == pc), "{} {c:?} {calls}", cell_name(m as usize)),
                Class::Dear => assert!(calls >= 1),
            }
        }
        println!("{}: {} ({} exchange, {} probes)", names(&p.moves().iter().map(|&c| c as u16).collect::<Vec<_>>()), names(&r.order), r.exchange.len(), r.probes.len());
    }
    // a forced position: Player 2 has a four (K11-N11, J11 blocked) and threatens the pair K10 K9 from K11; the
    // generator gives only O11, the exchange adds K8, which loses at once and goes last
    let p = pos("K10 K11 K9 L11 J11 M11 A1 N11");
    assert!(p.n4(2) > 0 && p.to_move == 1);
    let tt = Table::with_bytes(8 << 20);
    let r = portfolio(&tt, &p, 1, &j, 24, true, &portfolio_opts(4));
    println!("forced: {} (lost {})", names(&r.order), r.lost);
    assert_eq!(r.order, vec![cell("O11"), cell("K8")]);
    assert_eq!(r.lost, 1);
}

/// Dear candidates move behind the others only when some probe proved its pass position. At K10 J11 no move wins
/// after a pass within a small cap, so every probe is dear and the order is the one without probes (the engine's
/// first move first), not the lists' unprobed tails first; at ...J9 G11, where probes prove, the dear candidates
/// outside the exchange come after all the others.
#[test]
fn dear_moves_go_last_only_when_probes_tell_apart() {
    let j = job();
    let p = pos("K10 J11");
    let o = |probe: usize| OrderOpts { probe_nodes: 300, ..portfolio_opts(probe) };
    let none = portfolio(&Table::with_bytes(16 << 20), &p, 1, &j, 24, true, &o(0));
    let all = portfolio(&Table::with_bytes(16 << 20), &p, 1, &j, 24, true, &o(6));
    println!("K10 J11: no probes {}; probes {:?}; with probes {}", names(&none.order), all.probes, names(&all.order));
    assert_eq!(all.probes.len(), 6);
    assert!(all.probes.iter().all(|x| x.1 == Class::Dear), "{:?}", all.probes);
    assert_eq!(all.order, none.order);
    assert_eq!(all.order[0], all.engine[0]);
    // probes that prove: the dear ones (outside book, table and exchange) last among the live candidates (at width
    // 48: at 24 they fall off the end)
    let p = pos("K10 J11 H10 J10 J9 G11");
    let tt = Table::with_bytes(64 << 20);
    let r = portfolio(&tt, &p, 1, &j, 48, true, &portfolio_opts(10));
    assert!(r.probes.iter().any(|x| x.1 != Class::Dear) && r.probes.iter().any(|x| x.1 == Class::Dear), "{:?}", r.probes);
    let dear: Vec<u16> = r.probes.iter().filter(|x| x.1 == Class::Dear && !r.exchange.contains(&x.0)).map(|x| x.0).collect();
    let live = r.order.iter().position(|&m| matches!(prior(&tt, &{ let mut q = p.clone(); q.make(m as usize); q }, 1, 10), Prior::Disproved)).unwrap_or(r.order.len());
    let first = r.order.iter().position(|m| dear.contains(m)).expect("a dear candidate in the list");
    assert!(r.order[first..live].iter().all(|m| dear.contains(m)), "{}", names(&r.order));
}

/// With `--or-portfolio --or-engine` (no book) the main line's winners come early: J12 in the first 3 after
/// ...J9 G11, ...J9 H8 and ...J9 L11, and L9 in the first 3 at the H10 tree's L10 node.
#[test]
fn known_winners_come_early() {
    let j = job();
    let cases = [
        ("K10 J11 H10 J10 J9 G11", "J12"),
        ("K10 J11 H10 J10 J9 H8", "J12"),
        ("K10 J11 H10 J10 J9 L11", "J12"),
        ("K10 J11 H10 J10 J9 K8 J12 G11 K12 H12 L12 F10 J13 H10 J9 L11 J10 L10", "L9"),
    ];
    let mut bad = Vec::new();
    for (s, w) in cases {
        let p = pos(s);
        let tt = Table::with_bytes(64 << 20);
        let r = portfolio(&tt, &p, 1, &j, 24, true, &portfolio_opts(10));
        let k = r.order.iter().position(|&m| m == cell(w));
        println!("{s}: {w} at {k:?}; {}", log_line(&p, &r));
        if !k.is_some_and(|k| k < 3) {
            bad.push(format!("{s}: {w} at {k:?}"));
        }
    }
    assert!(bad.is_empty(), "{bad:?}");
}

/// Free-rule positions from random play with a threat-space win (`vct`) for the side to move but no
/// continuous-four win (as in tests/ptree.rs): small tactical proofs with quiet defender nodes.
fn tactical_positions(n: usize, seed: u64) -> Vec<Position> {
    let mut rng = Rng(seed);
    let mut out = Vec::new();
    for g in 0..3000 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(false);
        while p.winner == 0 && p.move_count < 12 + (g % 10) {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.move_count < 1 || p.near[0][c] > 0).collect();
            p.make(near[rng.below(near.len())]);
        }
        let me = p.to_move;
        if p.winner != 0 || p.n4(3 - me) > 0 || p.winning_move(me).is_some() || Vcf::new(20_000).with_capture_threats(false).solve(&mut p.clone(), 8).is_some() {
            continue;
        }
        if Vct::new(60_000).with_options(false, VCT_THREATS).solve(&mut p.clone(), 3).is_none() {
            continue;
        }
        out.push(p);
    }
    out
}

/// Trees grown with the portfolio (book, probes, exchange; 1 and 2 threads) keep their structure, and the
/// proofs they find pass the zone-free checker.
#[test]
fn portfolio_trees_stay_sound() {
    let _g = global();
    let (mut proven, mut checked) = (0, 0);
    for (k, p) in tactical_positions(6, 4242).iter().enumerate() {
        let att = p.to_move;
        // a book move at the root that is most likely wrong (far corners): it can only cost work
        let line = p.moves().iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ");
        set_for_test(OrderOpts { book: book(&format!("{line} => A1 T19\n")), ..portfolio_opts(4) });
        let tt = Table::with_bytes(64 << 20);
        let o = TreeOpts { job_nodes: 30, or_engine: k % 2 == 0, ..Default::default() };
        let m = Mutex::new(Tree::new(&p.moves(), false, att, o).unwrap());
        let stop = AtomicBool::new(false);
        run(&m, &tt, 1 + k % 2, &Ctl { stop: &stop, max_jobs: 1500, log: &|_s: &str| {} });
        let t = m.into_inner().unwrap();
        t.validate().unwrap();
        assert!(t.nodes.iter().all(|n| !n.busy && !n.gen_busy));
        assert_ne!(t.nodes[0].dn, 0, "a real disproof of a position with a threat-space win");
        if t.nodes[0].pn != 0 {
            continue;
        }
        proven += 1;
        if t.nodes.len() > 120 {
            continue;
        }
        let mut c = CheckOpts::new(10, 5, 200_000);
        c.threads = 1;
        let r = t.verify(&c);
        println!("position {k}: {} nodes, verified {} ({} OR, {} AND, {}/{} re-proved)", t.nodes.len(), r.verified(), r.or_nodes, r.and_nodes, r.confirmed, r.checked);
        assert!(r.refuted.is_empty(), "{:?}", r.refuted);
        assert!(r.verified(), "{:?}", r.unconfirmed);
        checked += 1;
    }
    set_for_test(OrderOpts::default());
    println!("{proven} proven, {checked} checked");
    assert!(proven >= 3, "only {proven} trees proven");
    assert!(checked >= 2, "only {checked} proofs checked");
}
