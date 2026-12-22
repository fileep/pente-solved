//! End to end: the emitter (`pente_core::certify`) writes certificates for small positions found or proved on the
//! fly (strict mode, small budgets), the trusted checker (certcheck) and the independent engine re-checker
//! (`recheck`) must both accept them, and every corruption must be rejected by both. Plus the hygiene refusal, a
//! planted hole, and a far reply that really refutes the old line.
use super::recheck::recheck;
use pente_core::board::*;
use pente_core::certify::*;
use pente_core::dfpn::*;
use pente_core::play::Rng;
use pente_core::ptree::{TreeOpts, put_proof};
use pente_core::threat::Vcf;
use pente_core::unfold::Hints;

fn mv(s: &str) -> Vec<usize> {
    s.split([' ', ',']).filter(|t| !t.is_empty()).map(|t| parse_cell(t).unwrap_or_else(|| panic!("bad cell {t}"))).collect()
}

fn names(m: &[usize]) -> String {
    m.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}

fn tmp(name: &str) -> String {
    let d = std::env::var("CERT_SCRATCH").unwrap_or_else(|_| std::env::temp_dir().to_string_lossy().into_owned());
    std::path::Path::new(&d).join(format!("cert-e2e-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

fn small() -> EmitOpts {
    EmitOpts { vcf_nodes: 20_000, vcf_depth: 12, repair_nodes: 0, repair_bytes: 32 << 20, memo_bytes: 4 << 20, progress: false, ..EmitOpts::default() }
}

/// Runs the emitter in a thread with a large stack; returns the bytes and the report.
fn emit(root: &[usize], hints: &[Hints], o: &EmitOpts) -> (Vec<u8>, EmitReport) {
    let (root, hints, o) = (root.to_vec(), hints.to_vec(), o.clone());
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let mut buf = Vec::new();
            let r = certify(&root, &hints, &o, &mut buf, "{\"test\":true}").expect("certify");
            (buf, r)
        })
        .unwrap()
        .join()
        .unwrap()
}

fn check(b: &[u8]) -> Result<certcheck::check::Accepted, certcheck::check::Reject> {
    let b = b.to_vec();
    std::thread::Builder::new().stack_size(64 << 20).spawn(move || certcheck::check::check_file(&b[..])).unwrap().join().unwrap()
}

fn rechk(b: &[u8]) -> Result<usize, String> {
    let b = b.to_vec();
    std::thread::Builder::new().stack_size(256 << 20).spawn(move || recheck(&b)).unwrap().join().unwrap()
}

/// Both checkers' verdicts, asserted equal; true when accepted.
fn agree(b: &[u8], what: &str) -> bool {
    let a = check(b);
    let r = rechk(b);
    assert_eq!(a.is_ok(), r.is_ok(), "{what}: certcheck {:?} vs re-checker {:?}", a.as_ref().map(|x| x.segments).map_err(|e| e.why), r);
    a.is_ok()
}

/// Every corruption kind that applies must be rejected by both checkers; the targeted kinds by certcheck for their
/// own reason: bad-def by the default's test, p1-at-p2 by the side test, flip-p1 inside the kept child (whose
/// position is now another one: positions are rebuilt along edges).
fn corruptions_rejected(b: &[u8], what: &str) -> usize {
    use certcheck::check::Why;
    let mut n = 0;
    for &k in certcheck::corrupt::KINDS.iter() {
        let Ok(bad) = certcheck::corrupt::corrupt(b, k, None) else { continue };
        if bad == b {
            continue;
        }
        assert!(!agree(&bad, &format!("{what} corrupted by {k}")), "{what} corrupted by {k} was accepted");
        let r = check(&bad).expect_err("rejected");
        match k {
            "bad-def" => assert_eq!(r.why, Why::DefaultNotWin, "{what}: bad-def rejected for {:?}", r.why),
            "p1-at-p2" => assert_eq!(r.why, Why::WrongSide, "{what}: p1-at-p2 rejected for {:?}", r.why),
            "flip-p1" => {
                let c = certcheck::ast::parse(b).unwrap();
                let path = certcheck::corrupt::first_p1(&c).unwrap();
                let at = certcheck::ast::offset_of(&c, &path).unwrap();
                let len = certcheck::ast::item_len(certcheck::ast::get_mut(&mut c.clone(), &path).unwrap());
                assert_eq!(r.record, Some(path.record as u64), "{what}: flip-p1 rejected in another record");
                let o = r.offset as usize;
                assert!(o >= at + 2 && o < at + len, "{what}: flip-p1 rejected at body offset {o} ({:?}), not inside the child [{}, {})", r.why, at + 2, at + len);
            }
            _ => {}
        }
        n += 1;
    }
    n
}

fn census(b: &[u8]) -> certcheck::census::Census {
    certcheck::census::census_file(b).expect("census")
}

/// Compaction (untrusted, `certcheck::compact`) of a certificate in memory.
fn compact_bytes(b: &[u8]) -> (Vec<u8>, certcheck::compact::CompactReport) {
    let p = certcheck::compact::plan(b).expect("compaction plan");
    let mut out = Vec::new();
    let r = certcheck::compact::rewrite(b, &mut out, &p).expect("compaction");
    (out, r)
}

/// The emitter's counts equal the checker's: bytes, segments (all anchors are segments: no assumptions), holes.
fn counts_equal(b: &[u8], r: &EmitReport, what: &str) {
    let c = census(b);
    assert_eq!(r.bytes as usize, b.len(), "{what}: emitter bytes");
    assert_eq!(c.bytes as usize, b.len(), "{what}: census bytes");
    assert_eq!(c.segments, r.segments, "{what}: segments");
    assert_eq!(c.holes as usize, r.holes.len(), "{what}: holes");
    if let Ok(a) = check(b) {
        assert_eq!(a.segments, r.segments, "{what}: checker segments");
        assert_eq!(a.bytes as usize, b.len(), "{what}: checker bytes");
    }
}

fn report(what: &str, b: &[u8], r: &EmitReport) {
    let t0 = std::time::Instant::now();
    let ok = check(b).is_ok();
    let secs = t0.elapsed().as_secs_f64();
    let c = census(b);
    println!(
        "{what}: {} bytes, {} segments ({} unreferenced), {} holes, checker {} in {:.3} s ({:.0} plays/s); emitter {:.2} s: {}",
        b.len(),
        r.segments,
        c.unreferenced().0,
        r.holes.len(),
        if ok { "ACCEPTED" } else { "REJECTED" },
        secs,
        c.plays as f64 / secs.max(1e-9),
        r.stats.seconds,
        stats_json(r)
    );
}

/// Deterministic free games played near the stones until Player 1 to move has a continuous-four win of at least
/// `min_att` attacker moves (and no immediate win).
fn vcf_positions(n: usize, min_att: usize) -> Vec<Vec<usize>> {
    let mut rng = Rng(0x5EED);
    let mut out = Vec::new();
    for g in 0..4000 {
        if out.len() >= n {
            break;
        }
        let mut p = Position::new(false);
        p.make(CENTER);
        let mut moves = vec![CENTER];
        // an even number of stones played: Player 1 to move
        let len = 10 + 2 * (g % 8);
        while p.move_count < len && p.winner == 0 {
            let near: Vec<usize> = p.legal_moves().into_iter().filter(|&c| p.near[0][c] > 0).collect();
            let m = near[rng.below(near.len())];
            p.make(m);
            moves.push(m);
        }
        if p.winner != 0 || p.to_move != 1 || p.winning_move(1).is_some() || p.winning_move(2).is_some() {
            continue;
        }
        let mut v = Vcf::new(20_000);
        if let Some(line) = v.solve(&mut p, 10) {
            if line.len().div_ceil(2) >= min_att {
                out.push(moves);
            }
        }
    }
    out
}

#[test]
fn a_vcf_wins_certified_and_corruptions_rejected() {
    let ps = vcf_positions(3, 3);
    assert_eq!(ps.len(), 3, "found {} VCF positions", ps.len());
    for (i, root) in ps.iter().enumerate() {
        let (b, r) = emit(root, &[], &small());
        let what = format!("vcf{i} ({})", names(root));
        report(&what, &b, &r);
        assert!(r.holes.is_empty(), "{what}: holes {:?}", r.holes.iter().map(|h| hole_line(root, h)).collect::<Vec<_>>());
        assert!(agree(&b, &what), "{what} rejected: {:?}", check(&b).err());
        counts_equal(&b, &r, &what);
        let c = census(&b);
        assert_eq!(c.holes, 0);
        assert!(c.items[3] > 0, "{what}: a VCF certificate has P2D nodes");
        assert_eq!(c.unreferenced().0, 0, "{what}: no garbage segments in default mode");
        let n = corruptions_rejected(&b, &what);
        assert!(n >= 6, "{what}: only {n} corruptions applied");
        let (in_meta, outside) = fuzz(&b, 60, &what, 0x9E37_79B9_7F4A_7C15 ^ i as u64);
        println!("{what}: {n} corruption kinds rejected by both; 60 flips, accepted by both: {in_meta} inside META, {outside} outside");
    }
}

const QUIET: &str = "K10 A1 K9 T1 L12 A19 M13 T19";

/// A strict proofs file of the quiet win (no VCF at the root; df-pn proves it), written by a fresh table.
fn quiet_proofs() -> (String, u64) {
    let root = mv(QUIET);
    let mut p = Position::from_moves(&root, false).unwrap();
    assert!(Vcf::new(200_000).solve(&mut p, 20).is_none(), "the quiet position must have no continuous-four win");
    let tt = Table::with_bytes(64 << 20);
    let mut d = Dfpn::new(&tt, 1, TreeOpts::default().job);
    d.limit = 200_000;
    assert_eq!(d.solve(&mut p), Some(true), "df-pn proves the quiet win within 200k MID");
    let mid = d.stats.mid_calls;
    let path = tmp("quiet-proofs.bin");
    let saved = tt.save_proofs_with(&path, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    assert_eq!(saved.mode, 0x0001, "a strict run's proofs file is tagged 0x0001");
    (path, mid)
}

#[test]
fn b_to_i_quiet_win_from_a_strict_proof() {
    let root = mv(QUIET);
    let (path, mid) = quiet_proofs();
    println!("quiet win proved by df-pn in {mid} MID calls; proofs {path}");
    let (hints, notes) = load_hints(&[path.clone()], false, false, false).expect("strict file admitted");
    assert_eq!(notes[0].tag, Some(0x0001));

    // (b) certified from the strict file
    let o = EmitOpts { repair_nodes: 50_000, ..small() };
    let (b, r) = emit(&root, &hints, &o);
    report("quiet (b)", &b, &r);
    assert!(r.holes.is_empty(), "(b) holes {:?}", r.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
    assert!(r.stats.src_file > 0, "(b) the file's hints were used");
    assert!(agree(&b, "(b)"));
    counts_equal(&b, &r, "(b)");
    corruptions_rejected(&b, "(b)");
    // (b2) four threads, the proofs read in place (moves only, then all of them): no holes, accepted
    for all in [false, true] {
        let (h, _) = load_hints(&[path.clone()], false, false, all).unwrap();
        let (b, r) = emit(&root, &h, &EmitOpts { threads: 4, seed_in_place: 1 + all as u8, ..o.clone() });
        assert!(r.holes.is_empty(), "(b2) holes {:?}", r.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
        assert!(agree(&b, "(b2)"));
    }
    // the root's Player 1 move, from the certificate
    let cert = certcheck::ast::parse(&b).unwrap();
    let certcheck::ast::Record::Segment { body: certcheck::ast::Item::P1 { m, .. }, .. } = cert.records.iter().rev().find(|r| matches!(r, certcheck::ast::Record::Segment { .. })).unwrap() else {
        panic!("(b) root item is not a Player 1 move")
    };
    let m0 = from_chk_e(*m);
    println!("(b) root move {}", cell_name(m0));

    // (c) no hints, no repairs: the root is a hole, listed, and the certificate is rejected
    let (bc, rc) = emit(&root, &[], &EmitOpts { templates: false, ..small() });
    assert!(!rc.holes.is_empty(), "(c) a hole at the root");
    let line = hole_line(&root, &rc.holes[0]);
    println!("(c) hole line: {line}");
    assert!(line.contains(&names(&root).replace(' ', ",")));
    assert!(!agree(&bc, "(c)"));
    assert_eq!(census(&bc).holes as usize, rc.holes.len());

    // (d) no hints, repairs on: proved by the emitter's own strict df-pn
    let (bd, rd) = emit(&root, &[], &EmitOpts { repair_nodes: 200_000, ..small() });
    report("quiet (d)", &bd, &rd);
    assert!(rd.holes.is_empty(), "(d) holes {:?}", rd.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
    assert!(rd.stats.repair_proven > 0);
    assert!(agree(&bd, "(d)"));

    // (e) a Player 2-to-move root (the proof's move appended)
    let mut root_e = root.clone();
    root_e.push(m0);
    let (be, re) = emit(&root_e, &hints, &o);
    report("quiet (e)", &be, &re);
    assert!(re.holes.is_empty());
    assert!(agree(&be, "(e)"));

    // (h) a planted hole: the Player 1 node after one explicitly answered reply gets no candidates (templates,
    // sharing and shadows off, no repairs, so the certificate is one tree, the walk is deterministic and no other
    // move source routes around the hole): exactly that hole, listed with its path, and the certificate is rejected
    // by both checkers. The reply is the farthest explicit reply (from the nearest other stone) whose answer is not
    // an immediate win.
    let oh0 = EmitOpts { templates: false, share: false, memo_bytes: 0, shadows: false, ..small() };
    let (bh0, rh0) = emit(&root, &hints, &oh0);
    assert!(rh0.holes.is_empty() && agree(&bh0, "(h) unplanted"));
    let target = planted_target(&bh0).expect("(h) an explicit reply answered by a quiet Player 1 move");
    let (path, dist) = target;
    let oh = EmitOpts { blind: vec![path.clone()], ..oh0 };
    let (bh, rh) = emit(&root, &hints, &oh);
    let lines: Vec<String> = rh.holes.iter().map(|h| hole_line(&root, h)).collect();
    println!("(h) planted under {} (distance {dist}): holes {lines:?}", names(&path));
    assert_eq!(rh.holes.len(), 1, "(h) exactly the planted hole");
    assert_eq!(rh.holes[0].path, path);
    assert_eq!(rh.holes[0].reason, "Blind");
    assert_eq!(rh.holes[0].dist, dist);
    assert!(lines[0].contains(&names(&root).replace(' ', ",")));
    assert!(!agree(&bh, "(h)"));
    assert_eq!(census(&bh).holes, 1);

    // fuzz: random byte flips of (b), both checkers agree on every one
    let (in_meta, outside) = fuzz(&b, 150, "(b)", 0x1234_5678_9ABC_DEF1);
    println!("(b) fuzz: 150 flips, accepted by both: {in_meta} inside META, {outside} outside");
}

/// `n` random single-bit flips of `b`: the trusted checker and the re-checker must give the same verdict on each
/// (a flip the trusted checker accepts must be one the engine-rules re-checker accepts too). Returns how many were
/// accepted with the flipped byte inside the META record's text (skipped by both) and outside it (a byte change that
/// keeps a valid proof, accepted by both independent checkers; printed with its offset).
fn fuzz(b: &[u8], n: usize, what: &str, seed: u64) -> (usize, usize) {
    let spans = certcheck::ast::record_spans(b).expect("framing");
    let in_meta = |at: usize| spans.iter().any(|&(t, s0, e)| t == certcheck::check::REC_META && at >= s0 + 5 && at < e);
    let mut x: u64 = seed | 1;
    let (mut inside, mut outside) = (0, 0);
    for _ in 0..n {
        let mut f = b.to_vec();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let at = (x as usize) % f.len();
        f[at] ^= 1 << ((x >> 40) % 8);
        if agree(&f, &format!("{what} flipped at {at}")) {
            if in_meta(at) {
                inside += 1;
            } else {
                outside += 1;
                println!("{what}: flip at byte {at} (outside META) accepted by both checkers");
            }
        }
    }
    (inside, outside)
}

fn from_chk_e(c: u16) -> usize {
    super::recheck::from_chk(c)
}

/// In a one-segment certificate: the move path (engine cells, from the root) to the farthest explicit Player 2
/// reply whose answer is a quiet Player 1 move (not an immediate win), and that reply's Chebyshev distance to the
/// nearest other stone after it.
fn planted_target(b: &[u8]) -> Option<(Vec<usize>, i32)> {
    use certcheck::ast::{Item, Record, Slot};
    use certcheck::rules::{Pos, play};
    fn walk(it: &Item, pos: &Pos, path: &mut Vec<u16>, best: &mut Option<(Vec<u16>, i32)>) {
        match it {
            Item::P1 { m, child } => {
                path.push(*m);
                walk(child, &play(pos, *m), path, best);
                path.pop();
            }
            Item::P2 { slots, .. } => {
                for (r, s) in certcheck::ast::slot_cells(pos, slots) {
                    let Slot::Item(ch) = s else { continue };
                    let q = play(pos, r);
                    if matches!(ch, Item::P1 { .. }) {
                        let (rx, ry) = ((r % 19) as i32, (r / 19) as i32);
                        let d = (0..361u16).filter(|&c| c != r && q.cells[c as usize] != 0).map(|c| ((c % 19) as i32 - rx).abs().max(((c / 19) as i32 - ry).abs())).min().unwrap_or(99);
                        if best.as_ref().is_none_or(|(_, bd)| d > *bd) {
                            let mut p = path.clone();
                            p.push(r);
                            *best = Some((p, d));
                        }
                    }
                    path.push(r);
                    walk(ch, &q, path, best);
                    path.pop();
                }
            }
            _ => {}
        }
    }
    let c = certcheck::ast::parse(b).ok()?;
    let segs: Vec<(&Pos, &Item)> = c.records.iter().filter_map(|r| if let Record::Segment { pos, body } = r { Some((pos, body)) } else { None }).collect();
    if segs.len() != 1 {
        return None;
    }
    let mut best = None;
    walk(segs[0].1, segs[0].0, &mut Vec::new(), &mut best);
    best.map(|(p, d)| (p.into_iter().map(from_chk_e).collect(), d))
}

#[test]
fn f_symmetric_root_shares_with_a_symmetry_and_templates() {
    // two open threes, mirror-symmetric (s = 4), Player 2 to move
    let root = mv("K10 A1 F9 T1 F10 A19 F11 T19 O9 A10 O10 T10 O11");
    let o = EmitOpts { templates: false, anchor_min: 8, ..small() };
    let (b, r) = emit(&root, &[], &o);
    report("symmetric (f)", &b, &r);
    assert!(r.holes.is_empty());
    assert!(agree(&b, "(f)"));
    let c = census(&b);
    assert!(c.refs_sym > 0 && r.stats.share_hits_sym > 0, "(f) a REF with a symmetry: census {} emitter {}", c.refs_sym, r.stats.share_hits_sym);
    // compaction: every anchor is reachable here, so it gives the same bytes; with three Player 1 candidates per node
    // the losers' anchored subtrees are unreachable, and compaction drops them (both checkers accept before and after)
    let (bc, rc) = compact_bytes(&b);
    assert_eq!((rc.dropped(), &bc), (0, &b), "(f) compaction with nothing to drop");
    let (b3, r3) = emit(&root, &[], &EmitOpts { p1_tries: 3, ..o.clone() });
    assert!(r3.holes.is_empty() && agree(&b3, "(f) three candidates"));
    let (b3c, c3) = compact_bytes(&b3);
    let unref = census(&b3).unreferenced().0;
    println!("(f) three candidates per node: {} bytes, {} segments, {unref} unreferenced; compacted: {} dropped, {} bytes", b3.len(), r3.segments, c3.dropped(), b3c.len());
    assert!(c3.dropped() >= unref, "(f) compaction drops at least the unreferenced anchors");
    assert_eq!(census(&b3c).unreferenced().0, 0);
    assert!(agree(&b3c, "(f) three candidates, compacted"));
    // the same with templates: most replies take Player 1's line after a pass
    let (bt, rt) = emit(&root, &[], &small());
    report("symmetric with templates", &bt, &rt);
    assert!(rt.holes.is_empty());
    assert!(rt.stats.template_used > 0 && rt.stats.template_instances > 300);
    assert!(agree(&bt, "(f) templates"));
    assert!(bt.len() * 4 < b.len(), "templates shrink the certificate: {} vs {}", bt.len(), b.len());
    corruptions_rejected(&bt, "(f) templates");
}

#[test]
fn g_nonstrict_inputs_refused_unless_allowed() {
    let root = mv(QUIET);
    let p = Position::from_moves(&root, false).unwrap();
    let tt = Table::with_bytes(1 << 20);
    put_proof(&tt, &p, 1, mv("K11")[0] as u16);
    tt.note_loaded_mode(pente_core::hygiene::NEAR | pente_core::hygiene::LATTICE);
    let path = tmp("farm-proofs.bin");
    let s = tt.save_proofs_with(&path, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    assert_eq!(s.mode, 0x0013);
    let e = load_hints(&[path.clone()], false, false, false).err().expect("a 0x0013 file is refused");
    println!("(g) refused: {e}");
    assert!(load_hints(&[path.clone()], true, false, false).is_ok(), "(g) allowed with --allow-nonstrict-inputs");
}

#[test]
fn i_a_far_reply_that_refutes_the_old_line() {
    // Player 2 has 4 pairs (captured at the top right); Player 1 has the open three K9-K11 and a far pair C10 D10.
    // Player 2's B10 threatens the 5th pair at E10, so the old line (Player 1 makes the open four K12) loses.
    let mut root = mv("K10 T19 S19 P18 R19 Q19 A1 T17 S17 P16 R17 Q17 C1 T15 S15 P14 R15 Q15 E1 T13 S13 P12 R13 Q13");
    root.extend(mv("K9 B3 K11 D3 C10 F3 D10"));
    let mut p = Position::from_moves(&root, false).unwrap();
    assert_eq!((p.captures[2], p.to_move), (4, 2), "the root: 4 pairs for Player 2, Player 2 to move");
    let far = parse_cell("B10").unwrap();
    let old = parse_cell("K12").unwrap();
    // an A1-style (non-strict) proofs file whose hint after B10 is the old line
    p.make(far);
    let tt = Table::with_bytes(1 << 20);
    put_proof(&tt, &p, 1, old as u16);
    tt.note_loaded_mode(pente_core::hygiene::NEAR);
    p.undo();
    let path = tmp("a1-proofs.bin");
    tt.save_proofs_with(&path, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    assert!(load_hints(&[path.clone()], false, false, false).is_err());
    let (hints, _) = load_hints(&[path], true, false, false).unwrap();
    let (b, r) = emit(&root, &hints, &EmitOpts { repair_nodes: 30_000, ..small() });
    report("far refutation (i)", &b, &r);
    assert!(r.stats.refuted > 0, "(i) the old line was refuted by Player 2's 5th pair");
    let accepted = agree(&b, "(i) emitter output");
    if r.holes.is_empty() {
        assert!(accepted);
        // the move after B10 is not the old one
        let c = certcheck::ast::parse(&b).unwrap();
        let mut seen = false;
        certcheck::ast::walk(&c, &mut |it, pos, _| {
            if let certcheck::ast::Item::P1 { m, .. } | certcheck::ast::Item::P1Win { m } = it {
                if pos.cells[super::recheck::to_chk(far) as usize] == 2 && pos.cells.iter().filter(|&&v| v != 0).count() == p.n_stones + 1 {
                    assert_ne!(super::recheck::from_chk(*m), old, "(i) the old line after B10");
                    seen = true;
                }
            }
        });
        println!("(i) proved with a different move after B10 (seen {seen})");
    } else {
        assert!(!accepted);
        println!("(i) holes: {:?}", r.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
    }
    // a hand-made certificate for the position after B10 that answers with the old line: both checkers reject it
    // (Player 2 answers the open four K9-K12 by taking C10 D10 at E10, its 5th pair)
    let mut root_far = root.clone();
    root_far.push(far);
    let mut q = Position::from_moves(&root_far, false).unwrap();
    let after_old = {
        q.make(old);
        let c = to_cpos(&q);
        q.undo();
        c
    };
    let chk = super::recheck::to_chk;
    let d = chk(parse_cell("K13").unwrap());
    let mut block = Vec::new();
    certcheck::write::push_p1win(&mut block, chk(parse_cell("K8").unwrap()));
    let mut old_line = Vec::new();
    certcheck::write::push_p1(&mut old_line, chk(old));
    certcheck::write::push_p2d(&mut old_line, d);
    certcheck::write::push_slots(&mut old_line, &after_old, |rr| if rr == d { certcheck::write::Slot::Item(&block) } else { certcheck::write::Slot::Def });
    let root_far_chk: Vec<u16> = root_far.iter().map(|&c| chk(c)).collect();
    let fb = certcheck::write::cert_bytes(&root_far_chk, &[(to_cpos(&q), old_line)]);
    let v = check(&fb);
    println!("(i) the old line after B10: certcheck {:?}, re-checker {:?}", v.as_ref().err().map(|e| e.why), rechk(&fb).err());
    assert!(!agree(&fb, "(i) old line"), "(i) the old line must be rejected");
    assert_eq!(v.err().map(|e| e.why), Some(certcheck::check::Why::P2Wins(chk(parse_cell("E10").unwrap()))));
}

#[test]
fn j_shadow_hints_replay_the_pass_line() {
    // The (f) root (two open threes, Player 2 to move) and a strict proofs file with ONE record: the pass position
    // (Player 2 passes) with Player 1's move O12, an open four. No real position after a reply is in the file, as
    // when a pass proof's replay steps were not stored.
    let root = mv("K10 A1 F9 T1 F10 A19 F11 T19 O9 A10 O10 T10 O11");
    let mut pass = Position::from_moves(&root, false).unwrap();
    pente_core::threat::flip_side(&mut pass);
    let tt = Table::with_bytes(1 << 20);
    put_proof(&tt, &pass, 1, mv("O12")[0] as u16);
    let path = tmp("pass-proofs.bin");
    let saved = tt.save_proofs_with(&path, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    assert_eq!(saved.mode, 0x0001, "(j) a strict file");
    let (hints, _) = load_hints(&[path], false, false, false).expect("(j) strict file admitted");
    // no continuous fours, templates, repairs or sharing: Player 1's move after each reply can come only from the
    // shadow (the hint at the pass position)
    let o = EmitOpts { vcf_nodes: 0, templates: false, share: false, memo_bytes: 0, ..small() };
    let (_, r0) = emit(&root, &hints, &EmitOpts { shadows: false, ..o.clone() });
    let (b1, r1) = emit(&root, &hints, &o);
    println!(
        "(j) no VCF: without shadows {} holes; with shadows {} holes, {} moves from the shadow ({} resets, {} tried, {} drops): {:?}",
        r0.holes.len(),
        r1.holes.len(),
        r1.stats.src_shadow,
        r1.stats.shadow_resets,
        r1.stats.shadow_hints,
        r1.stats.shadow_drops,
        r1.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>()
    );
    assert!(r0.holes.len() >= 300, "(j) without shadows every reply is a hole: {}", r0.holes.len());
    assert_eq!(r0.stats.src_shadow, 0);
    assert!(r1.stats.shadow_resets >= 1 && r1.stats.src_shadow >= 300, "(j) shadow moves {}", r1.stats.src_shadow);
    // only the replies on the shadow's line (its move and the open four's ends) defeat it
    assert!(r1.holes.len() <= 10, "(j) holes with shadows: {}", r1.holes.len());
    assert_eq!(agree(&b1, "(j) no VCF"), r1.holes.is_empty());
    // with the continuous-four solver after the hints (--hint-first) the remaining lines close: accepted
    let (b2, r2) = emit(&root, &hints, &EmitOpts { vcf_first: false, templates: false, ..small() });
    report("shadow (j)", &b2, &r2);
    assert!(r2.holes.is_empty(), "(j) holes {:?}", r2.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
    // (mirror-image replies share one anchor, so about half the replies are walked)
    let others = r2.stats.src_vcf + r2.stats.src_file + r2.stats.src_repair;
    assert!(r2.stats.src_shadow >= 50 && r2.stats.src_shadow > others, "(j) shadow moves {} vs others {others}", r2.stats.src_shadow);
    assert!(agree(&b2, "(j)"));
    counts_equal(&b2, &r2, "(j)");
}

#[test]
fn k_quarter_turn_root_refs_with_s1_and_s3() {
    // four open threes, the orbit of L13 M13 N13 under the quarter turn (s = 1) about K10, and three orbits of corner
    // stones for Player 2: Player 2 to move, no default (no immediate win), templates off, every reply explicit and
    // anchored, so replies one quarter turn apart share an anchor through a REF with s = 1 or 3 (the symmetries that
    // tell the REF direction apart); both checkers accept, and the engine re-checker compares REFs with the engine's
    // own symmetry tables
    let root = mv("K10 A19 L13 T19 M13 T1 N13 A1 N9 A17 N8 R19 N7 T3 J7 C1 H7 C19 G7 T17 G11 R1 G12 A3 G13");
    let p = Position::from_moves(&root, false).unwrap();
    assert_eq!(p.to_move, 2);
    let cp = to_cpos(&p);
    for c in 0..361u16 {
        assert_eq!(cp.cells[certcheck::sym::sym_cell(1, c) as usize], cp.cells[c as usize], "(k) root not invariant under s = 1 at {c}");
    }
    let o = EmitOpts { templates: false, anchor_min: 8, ..small() };
    let (b, r) = emit(&root, &[], &o);
    report("quarter-turn (k)", &b, &r);
    assert!(r.holes.is_empty(), "(k) holes {:?}", r.holes.iter().map(|h| hole_line(&root, h)).collect::<Vec<_>>());
    assert!(agree(&b, "(k)"));
    counts_equal(&b, &r, "(k)");
    let c = census(&b);
    println!("(k) REFs by symmetry {:?}", c.refs_by_sym);
    assert!(c.refs_by_sym[1] > 0 && c.refs_by_sym[3] > 0, "(k) REFs under both quarter turns: {:?}", c.refs_by_sym);
    corruptions_rejected(&b, "(k)");
}

#[test]
fn l_repair_proof_without_a_move_is_recovered() {
    // The N10 holes: the repair df-pn proves a position in 1 MID at its terminal test (its own continuous four) and
    // stores the proof without a best move, so the table offers no move. With the emitter's own continuous-four
    // solver off, no hints and repairs on, EVERY Player 1 move of a continuous-four position must come from moves
    // recovered from the repair's proof: before the fix this was a hole (RepairFailed) at the root.
    let ps = vcf_positions(2, 3);
    assert_eq!(ps.len(), 2);
    for (i, root) in ps.iter().enumerate() {
        let what = format!("recover{i} ({})", names(root));
        let o = EmitOpts { vcf_nodes: 0, repair_nodes: 50_000, ..small() };
        let (b, r) = emit(root, &[], &o);
        report(&what, &b, &r);
        assert!(r.holes.is_empty(), "{what}: holes {:?}", r.holes.iter().map(|h| hole_line(root, h)).collect::<Vec<_>>());
        assert!(r.stats.repair_recovered > 0, "{what}: no move recovered ({} repairs, {} proven)", r.stats.repair_calls, r.stats.repair_proven);
        assert!(agree(&b, &what));
        counts_equal(&b, &r, &what);
        // the old behaviour, for the record: repairs proven without a move and no recovery are holes
        println!("{what}: {} repairs ({} MID), {} proven, {} moves recovered, {} without a move", r.stats.repair_calls, r.stats.repair_mid, r.stats.repair_proven, r.stats.repair_recovered, r.stats.repair_nomove);
    }
}

#[test]
fn goldens_recheck_equal() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("certcheck").join("tests").join("golden");
    let txt = std::fs::read_to_string(dir.join("golden.txt")).expect("golden.txt");
    let mut n = 0;
    for line in txt.lines().filter(|l| !l.trim().is_empty() && !l.starts_with('#')) {
        let mut it = line.split_whitespace();
        let (file, expect) = (it.next().unwrap(), it.next().unwrap());
        let b = std::fs::read(dir.join(file)).unwrap();
        let r = rechk(&b);
        let want_ok = !expect.starts_with("REJECTED");
        assert_eq!(r.is_ok(), want_ok, "{file}: re-checker {r:?}, golden.txt {expect}");
        if expect == "CONDITIONAL" {
            assert_eq!(r, Ok(1));
        }
        assert_eq!(agree(&b, file), want_ok, "{file}");
        n += 1;
    }
    assert!(n >= 30, "{n} goldens");
}
