//! The df-pn table across attackers, the proofs file format, and the disproof explainer.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::prove::ProveOpts;

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|c| parse_cell(c).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

fn opts(width: usize, max_depth: u16) -> ProveOpts {
    ProveOpts { attacker_width: width, max_depth, sim_budget: 4000, probe_nodes: 5000, hidden_nodes: 800, ..Default::default() }
}

/// Player 1 to move has an open three, so a continuous-four win. A search with Player 2 attacking, on a table
/// that already holds Player 1's proof, must not read that proof as its own (with unsalted keys it did, and
/// "proved" a win for the side that loses).
#[test]
fn attackers_do_not_share_entries() {
    let tt = Table::with_bytes(16 << 20);
    let mut p = pos("K10 C3 L10 C5 J10 C7");
    assert_eq!(p.to_move, 1);
    let mut d1 = Dfpn::new(&tt, 1, opts(6, 20));
    d1.limit = 10_000;
    assert_eq!(d1.solve(&mut p), Some(true));
    assert!(tt.get(table_key(&p, 1)).is_some_and(|e| e.pn == 0));
    assert!(tt.get(table_key(&p, 2)).is_none());
    let mut d2 = Dfpn::new(&tt, 2, opts(6, 20));
    d2.limit = 10_000;
    assert_ne!(d2.solve(&mut p), Some(true), "Player 2 'proven' to win where Player 1 wins");
    // certified modes only: the table's proofs files carry no uncertified-mode flag
    assert_eq!(tt.uncertified(), 0);
    // attacker 1's keys are the plain canonical keys (old proofs files hold exactly these)
    assert_eq!(table_key(&p, 1), p.canon_key());
    assert_ne!(table_key(&p, 2), p.canon_key());
}

fn tmp(name: &str) -> String {
    let d = std::env::temp_dir().join(format!("pente-dfpn-table-{}-{name}", std::process::id()));
    d.to_string_lossy().into_owned()
}

/// A best move for the saved proofs: a cell past index N*N (cells are padded indices), which an early version of
/// the file check refused
const BEST: u16 = idx(6, 12) as u16;

fn any_epoch() -> LoadOpts {
    LoadOpts { any_epoch: true, ..LoadOpts::default() }
}

#[test]
fn proofs_file_format() {
    let tt = Table::with_bytes(1 << 20);
    let a = pos("K10 C3 L10 C5 J10 C7");
    let b = pos("K10 C3 L10 C5 J10");
    let proof = Entry { pn: 0, dn: INF, best: BEST, width: 255, work: 50 };
    tt.put(table_key(&a, 1), proof);
    tt.put(table_key(&b, 2), proof);
    // a cheap proof (a leaf or a replay)
    tt.put(table_key(&b, 1), Entry { work: 1, ..proof });
    // the searched proofs only: a partial file, whose proofs reload tagged LOADED (their trees have holes)
    let path = tmp("v3.bin");
    let s = tt.save_proofs_with(&path, SaveOpts { min_work: 3, ..SaveOpts::default() }).unwrap();
    assert!(s.saved == 2 && s.eligible == 2 && !s.complete && s.bytes == std::fs::metadata(&path).unwrap().len());
    let t2 = Table::with_bytes(1 << 20);
    let r = t2.load_proofs_with(&path, LoadOpts::default()).unwrap();
    assert!(r.format == 3 && r.epoch == Some(PROOF_EPOCH) && !r.complete && r.records == 2 && r.stored == 2, "{r}");
    for (p, att) in [(&a, 1), (&b, 2)] {
        let e = t2.get(table_key(p, att)).unwrap();
        assert!(e.pn == 0 && e.dn == INF && e.width == LOADED && e.best == BEST && e.work == 50, "{e:?}");
    }
    assert!(t2.get(table_key(&a, 2)).is_none() && t2.get(table_key(&b, 1)).is_none());
    // every proof, the cheap ones too: a complete file, whose proofs come back as they were (replayable)
    let s = tt.save_proofs_with(&path, SaveOpts::default()).unwrap();
    assert!(s.saved == 3 && s.complete);
    let t3 = Table::with_bytes(1 << 20);
    assert!(t3.load_proofs_with(&path, LoadOpts::default()).unwrap().complete);
    for (p, att, work) in [(&a, 1, 50), (&b, 2, 50), (&b, 1, 1)] {
        let e = t3.get(table_key(p, att)).unwrap();
        assert!(e.pn == 0 && e.dn == INF && e.width == 255 && e.best == BEST && e.work == work, "{e:?}");
    }
    // into the table holding the LOADED proofs: the replayable records replace them
    let r = t2.load_proofs_with(&path, LoadOpts::default()).unwrap();
    assert!(r.stored == 3 && r.known == 0, "{r}");
    assert!(t2.get(table_key(&a, 1)).is_some_and(|e| e.width == 255));
    // and a partial file does not turn proofs back into LOADED ones
    tt.save_proofs_with(&path, SaveOpts { min_work: 3, ..SaveOpts::default() }).unwrap();
    let r = t2.load_proofs_with(&path, LoadOpts::default()).unwrap();
    assert!(r.stored == 0 && r.known == 2, "{r}");
    assert!(t2.get(table_key(&a, 1)).is_some_and(|e| e.width == 255));
    // the rules: recorded, and a file of the other rules is refused
    tt.save_proofs_with(&path, SaveOpts { tournament: Some(true), ..SaveOpts::default() }).unwrap();
    let t6 = Table::with_bytes(1 << 20);
    let e = t6.load_proofs_with(&path, LoadOpts { tournament: Some(false), any_epoch: true, ..LoadOpts::default() }).unwrap_err();
    assert!(e.kind() == std::io::ErrorKind::InvalidData && e.to_string().contains("tournament rule"), "{e}");
    assert_eq!(t6.census(usize::MAX), (0, 0, 0));
    assert_eq!(t6.load_proofs_with(&path, LoadOpts { tournament: Some(true), ..LoadOpts::default() }).unwrap().rules, RULES_TOURNAMENT);
    assert_eq!(t6.load_proofs_with(&path, LoadOpts::default()).unwrap().known, 3);
    // format 2 (key, best move records after the header): no proof epoch, so refused unless any epoch is allowed;
    // then loaded tagged LOADED (no tree saved below them)
    let v2 = tmp("v2.bin");
    let mut raw = b"PNPROOF\x02".to_vec();
    for p in [&a, &b] {
        raw.extend_from_slice(&table_key(p, 1).to_le_bytes());
        raw.extend_from_slice(&BEST.to_le_bytes());
    }
    std::fs::write(&v2, &raw).unwrap();
    let t4 = Table::with_bytes(1 << 20);
    let e = t4.load_proofs(&v2).unwrap_err();
    assert!(e.kind() == std::io::ErrorKind::InvalidData && e.to_string().contains("epoch"), "{e}");
    assert_eq!(t4.census(usize::MAX), (0, 0, 0));
    assert_eq!(t4.save_epoch(), PROOF_EPOCH);
    let r = t4.load_proofs_with(&v2, any_epoch()).unwrap();
    assert!(r.format == 2 && r.epoch.is_none() && r.stored == 2, "{r}");
    assert!(t4.get(table_key(&a, 1)).is_some_and(|e| e.pn == 0 && e.width == LOADED && e.best == BEST));
    // the table now holds proofs of no known epoch: what it saves records the unknown epoch, so the next run
    // refuses the file too unless told otherwise, and a LOADED proof saved in format 3 stays LOADED
    assert_eq!(t4.save_epoch(), UNKNOWN_EPOCH);
    let v2to3 = tmp("v2to3.bin");
    assert_eq!(t4.save_proofs(&v2to3, 0).unwrap(), 2);
    let t5 = Table::with_bytes(1 << 20);
    assert!(t5.load_proofs(&v2to3).unwrap_err().to_string().contains("epoch 0"));
    assert_eq!(t5.census(usize::MAX), (0, 0, 0));
    let r = t5.load_proofs_with(&v2to3, any_epoch()).unwrap();
    assert!(r.epoch == Some(UNKNOWN_EPOCH) && r.stored == 2, "{r}");
    assert!(t5.get(table_key(&b, 1)).is_some_and(|e| e.pn == 0 && e.width == LOADED));
    assert_eq!(t5.save_epoch(), UNKNOWN_EPOCH);
    let _ = std::fs::remove_file(&v2);
    let _ = std::fs::remove_file(&v2to3);
    // the old format: headerless records with unsalted keys, refused unless the attacker is given
    let old = tmp("v1.bin");
    let mut raw = Vec::new();
    for p in [&a, &b] {
        raw.extend_from_slice(&p.canon_key().to_le_bytes());
        raw.extend_from_slice(&BEST.to_le_bytes());
    }
    std::fs::write(&old, &raw).unwrap();
    let t3 = Table::with_bytes(1 << 20);
    let err = t3.load_proofs_with(&old, any_epoch()).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(t3.get(a.canon_key()).is_none());
    assert_eq!(t3.load_proofs_legacy(&old, 2).unwrap(), 2);
    assert!(t3.get(table_key(&a, 2)).is_some() && t3.get(table_key(&a, 1)).is_none());
    assert_eq!(t3.save_epoch(), UNKNOWN_EPOCH);
    assert!(t3.load_proofs_legacy(&path, 1).is_err(), "a new-format file read as an old one");
    let _ = std::fs::remove_file(&path);
    let _ = std::fs::remove_file(&old);
}

/// A format 3 file that is corrupted or truncated is refused whole: nothing of it reaches the table, so a damaged
/// file can never make a position look proven. So is one whose records are not proofs or whose best moves are off
/// the board, even with a checksum that matches. The size cap keeps the proofs of most work and makes the file
/// partial.
#[test]
fn proofs_file_checks() {
    // records start after the magic and the header
    const R0: usize = 16;
    let tt = Table::with_bytes(1 << 20);
    let ps = [pos("K10 C3 L10 C5 J10 C7"), pos("K10 C3 L10 C5 J10"), pos("K10 C3 L10 C5"), pos("K10 C3 L10")];
    for (k, p) in ps.iter().enumerate() {
        tt.put(table_key(p, 1), Entry { pn: 0, dn: INF, best: idx(k, 18) as u16, width: 255, work: [0, 1, 40, 9000][k] });
    }
    // an open entry and a disproof are not saved
    tt.put(table_key(&pos("K10"), 1), Entry { pn: 3, dn: 4, best: NOMOVE, width: 6, work: 100 });
    tt.put(table_key(&pos("K10 C3 L10 C5 J10 C7"), 2), Entry { pn: INF, dn: 0, best: NOMOVE, width: 255, work: 100 });
    let path = tmp("checks.bin");
    assert_eq!(tt.save_proofs(&path, 0).unwrap(), 4);
    let good = std::fs::read(&path).unwrap();
    assert_eq!(good.len(), R0 + 4 * 15 + 16);
    let t = Table::with_bytes(1 << 20);
    assert_eq!(t.load_proofs(&path).unwrap(), 4);
    for (k, p) in ps.iter().enumerate() {
        assert!(t.get(table_key(p, 1)).is_some_and(|e| e.pn == 0 && e.best == idx(k, 18) as u16));
    }
    assert!(t.get(table_key(&pos("K10"), 1)).is_none());
    let refused = |bytes: &[u8]| {
        std::fs::write(&path, bytes).unwrap();
        let t = Table::with_bytes(1 << 20);
        let e = t.load_proofs_with(&path, LoadOpts { any_epoch: true, ..LoadOpts::default() }).unwrap_err();
        assert_eq!(e.kind(), std::io::ErrorKind::InvalidData, "{e}");
        assert_eq!(t.census(usize::MAX), (0, 0, 0));
    };
    // one bit flipped in a record's key, in the header's epoch or its completeness flag: refused, nothing loaded
    for (at, bit) in [(R0 + 3, 0x10u8), (8, 1), (12, 1)] {
        let mut bad = good.clone();
        bad[at] ^= bit;
        refused(&bad);
    }
    // truncated (a whole record and the trailer gone, a whole record, part of a record)
    for cut in [good.len() - 16 - 15, good.len() - 15, good.len() - 5] {
        refused(&good[..cut]);
    }
    // a record turned into a non-proof tag
    let mut bad = good.clone();
    bad[R0 + 14] = 6;
    refused(&bad);
    // a best move off the board (a border cell, past the board's last cell, past the padded array), saved with
    // a checksum that matches, next to a record with the board's last cell
    for off in [idx(18, 18) as u16 + 1, 0, SIZE as u16] {
        let tb = Table::with_bytes(1 << 20);
        tb.put(table_key(&ps[0], 1), Entry { pn: 0, dn: INF, best: off, width: 255, work: 5 });
        tb.put(table_key(&ps[1], 1), Entry { pn: 0, dn: INF, best: idx(18, 18) as u16, width: 255, work: 5 });
        tb.save_proofs(&path, 0).unwrap();
        let bad = std::fs::read(&path).unwrap();
        refused(&bad);
    }
    // the same in a format 2 file (400: a cell of the left border)
    let mut raw = b"PNPROOF\x02".to_vec();
    raw.extend_from_slice(&table_key(&ps[0], 1).to_le_bytes());
    raw.extend_from_slice(&400u16.to_le_bytes());
    refused(&raw);
    // capped at 2 records: the two proofs of most work, in a partial file
    let s = tt.save_proofs_with(&path, SaveOpts { max: 2, ..SaveOpts::default() }).unwrap();
    assert!(s.saved == 2 && s.eligible == 4 && !s.complete);
    let t = Table::with_bytes(1 << 20);
    assert_eq!(t.load_proofs(&path).unwrap(), 2);
    assert!(t.get(table_key(&ps[3], 1)).is_some_and(|e| e.width == LOADED) && t.get(table_key(&ps[2], 1)).is_some_and(|e| e.width == LOADED));
    assert!(t.get(table_key(&ps[0], 1)).is_none() && t.get(table_key(&ps[1], 1)).is_none());
    let _ = std::fs::remove_file(&path);
}

/// Where loaded proofs came from is passed on. A table loaded from a file of no recorded epoch saves epoch 0,
/// unless the file was taken as this epoch (`assume_epoch`); one loaded from a file of no recorded rules, or from
/// files of both rules, saves no rules. A file refused on load leaves the table saving as before.
#[test]
fn proofs_file_provenance() {
    let a = pos("K10 C3 L10 C5 J10 C7");
    let b = pos("K10 C3 L10 C5 J10");
    let v2 = tmp("prov-v2.bin");
    let mut raw = b"PNPROOF\x02".to_vec();
    for p in [&a, &b] {
        raw.extend_from_slice(&table_key(p, 1).to_le_bytes());
        raw.extend_from_slice(&BEST.to_le_bytes());
    }
    std::fs::write(&v2, &raw).unwrap();
    // refused for an off-board best move: nothing loaded, and the table still saves as current
    let mut bad = raw.clone();
    bad[16..18].copy_from_slice(&400u16.to_le_bytes());
    let badp = tmp("prov-bad.bin");
    std::fs::write(&badp, &bad).unwrap();
    let t = Table::with_bytes(1 << 20);
    assert!(t.load_proofs_with(&badp, any_epoch()).is_err());
    assert_eq!(t.census(usize::MAX), (0, 0, 0));
    assert_eq!(t.save_epoch(), PROOF_EPOCH);
    assert_eq!(t.save_rules(Some(false)), RULES_FREE);
    // a format 2 file taken as this epoch loads without any_epoch, and the table saves as current; its rules
    // are unrecorded, so the table's are too
    let cur = LoadOpts { tournament: Some(false), assume_epoch: Some(PROOF_EPOCH), ..LoadOpts::default() };
    let r = t.load_proofs_with(&v2, cur).unwrap();
    assert!(r.format == 2 && r.stored == 2 && r.assumed_epoch == Some(PROOF_EPOCH), "{r}");
    assert!(t.get(table_key(&a, 1)).is_some_and(|e| e.pn == 0 && e.width == LOADED));
    assert_eq!(t.save_epoch(), PROOF_EPOCH);
    assert_eq!(t.save_rules(Some(false)), RULES_UNKNOWN);
    let f3 = tmp("prov-v3.bin");
    t.save_proofs_with(&f3, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    let t2 = Table::with_bytes(1 << 20);
    let r = t2.load_proofs_with(&f3, LoadOpts::default()).unwrap();
    assert!(r.epoch == Some(PROOF_EPOCH) && r.rules == RULES_UNKNOWN && r.stored == 2, "{r}");
    // taken as another epoch: refused without any_epoch
    let other = LoadOpts { assume_epoch: Some(PROOF_EPOCH + 1), ..LoadOpts::default() };
    let t3 = Table::with_bytes(1 << 20);
    assert!(t3.load_proofs_with(&v2, other).is_err());
    assert!(t3.load_proofs_with(&f3, other).is_err());
    assert_eq!(t3.census(usize::MAX), (0, 0, 0));
    assert_eq!(t3.save_epoch(), PROOF_EPOCH);
    // an epoch 0 file is refused, and taken as this epoch it loads and keeps the table current
    let t4 = Table::with_bytes(1 << 20);
    t4.load_proofs_with(&v2, any_epoch()).unwrap();
    assert_eq!(t4.save_epoch(), UNKNOWN_EPOCH);
    let f0 = tmp("prov-e0.bin");
    t4.save_proofs(&f0, 0).unwrap();
    let t5 = Table::with_bytes(1 << 20);
    assert!(t5.load_proofs(&f0).is_err());
    let r = t5.load_proofs_with(&f0, LoadOpts { assume_epoch: Some(PROOF_EPOCH), ..LoadOpts::default() }).unwrap();
    assert!(r.epoch == Some(UNKNOWN_EPOCH) && r.stored == 2, "{r}");
    assert_eq!(t5.save_epoch(), PROOF_EPOCH);
    // rules: a table loaded from files of one rule saves that rule; after files of both, it saves none
    let (free, tour) = (tmp("prov-free.bin"), tmp("prov-tour.bin"));
    let src = Table::with_bytes(1 << 20);
    src.put(table_key(&a, 1), Entry { pn: 0, dn: INF, best: BEST, width: 255, work: 50 });
    assert_eq!(src.save_rules(Some(true)), RULES_TOURNAMENT);
    src.save_proofs_with(&free, SaveOpts { tournament: Some(false), ..SaveOpts::default() }).unwrap();
    src.save_proofs_with(&tour, SaveOpts { tournament: Some(true), ..SaveOpts::default() }).unwrap();
    let t6 = Table::with_bytes(1 << 20);
    t6.load_proofs_with(&free, LoadOpts::default()).unwrap();
    assert_eq!(t6.save_rules(Some(false)), RULES_FREE);
    assert_eq!(t6.save_rules(Some(true)), RULES_UNKNOWN);
    t6.load_proofs_with(&tour, LoadOpts::default()).unwrap();
    assert_eq!(t6.save_rules(Some(false)), RULES_UNKNOWN);
    assert_eq!(t6.save_rules(Some(true)), RULES_UNKNOWN);
    for f in [&v2, &badp, &f3, &f0, &free, &tour] {
        let _ = std::fs::remove_file(f);
    }
}

/// The table's size: `with_bytes(actual_bytes(b))` allocates `actual_bytes(b)` (the benches' per-position
/// tables went through both and came out at half the size they printed).
#[test]
fn table_sizes() {
    for b in [1usize << 20, 3 << 20, 96 << 15, 4 << 20, 96 << 17] {
        let a = Table::actual_bytes(b);
        assert!(a <= b && a * 2 > b, "{b} -> {a}");
        assert_eq!(Table::with_bytes(a).bytes(), a);
        assert_eq!(Table::with_bytes(b).bytes(), a);
    }
}

/// With 4 plies Player 1 cannot make five from one stone: the search disproves the root, and the explainer
/// must find every attacker move refuted and a refuting reply at every defender node, all from the table.
#[test]
fn explain_a_depth_limited_disproof() {
    let tt = Table::with_bytes(16 << 20);
    let mut p = pos("K10 C3");
    let mut d = Dfpn::new(&tt, 1, opts(2, 4));
    d.limit = 200_000;
    assert_eq!(d.solve(&mut p), Some(false));
    let (lines, gaps) = d.explain_disproof(&p, 4);
    let text = lines.join("\n");
    assert_eq!(gaps, 0, "{text}");
    assert!(lines[0].starts_with("root (attacker to move): refuted"), "{text}");
    assert!(text.contains("Player 1 to move: 2 moves (width 2), 2 refuted"), "{text}");
    assert!(text.contains("Player 2 refutes with"), "{text}");
    assert!(text.contains("depth limit"), "{text}");
    assert!(!text.contains("NOT REFUTED"), "{text}");
}

/// A proof made by proof transfer (`TRANSFERRED`: no tree of its own in the table) is saved as a treeless `LOADED`
/// record: the complete file loads (the loader takes only `ANYW` and `LOADED` records) and offers it as proven but
/// never as a replay template; the other proofs reload as they were.
#[test]
fn transferred_proofs_save_as_loaded() {
    let tt = Table::with_bytes(1 << 20);
    let a = pos("K10 C3 L10 C5 J10 C7");
    let b = pos("K10 C3 L10 C5 J10");
    tt.put(table_key(&a, 1), Entry { pn: 0, dn: INF, best: BEST, width: TRANSFERRED, work: 0 });
    tt.put(table_key(&b, 2), Entry { pn: 0, dn: INF, best: BEST, width: 255, work: 7 });
    let path = tmp("transferred.bin");
    let s = tt.save_proofs_with(&path, SaveOpts::default()).unwrap();
    assert!(s.saved == 2 && s.complete, "{s:?}");
    let t2 = Table::with_bytes(1 << 20);
    let r = t2.load_proofs_with(&path, LoadOpts::default()).unwrap();
    assert!(r.complete && r.records == 2 && r.stored == 2, "{r}");
    let ea = t2.get(table_key(&a, 1)).unwrap();
    assert!(ea.pn == 0 && ea.width == LOADED && ea.best == BEST && ea.work == 0, "{ea:?}");
    let eb = t2.get(table_key(&b, 2)).unwrap();
    assert!(eb.pn == 0 && eb.width == 255 && eb.work == 7, "{eb:?}");
    // a table holding both positions as TRANSFERRED (proven, no tree): the replayable record of b takes b's place,
    // the treeless (LOADED) record of a leaves a's entry as it was
    let t3 = Table::with_bytes(1 << 20);
    for k in [table_key(&a, 1), table_key(&b, 2)] {
        t3.put(k, Entry { pn: 0, dn: INF, best: BEST, width: TRANSFERRED, work: 0 });
    }
    let r = t3.load_proofs_with(&path, LoadOpts::default()).unwrap();
    assert!(r.stored == 1 && r.known == 1, "{r}");
    assert!(t3.get(table_key(&b, 2)).is_some_and(|e| e.pn == 0 && e.width == 255 && e.work == 7));
    assert!(t3.get(table_key(&a, 1)).is_some_and(|e| e.pn == 0 && e.width == TRANSFERRED));
    let _ = std::fs::remove_file(&path);
}

/// Proofs of uncertified modes (proof transfer, VCT zones) mark the table (`Table::mark_uncertified`), and its
/// proofs files record the marks: such a file is refused unless `LoadOpts::uncertified` (`any_epoch` does not
/// load it), and a table that loads it passes the marks on to its own files.
#[test]
fn uncertified_proofs_files_are_marked() {
    let a = pos("K10 C3 L10 C5 J10 C7");
    let tt = Table::with_bytes(1 << 20);
    tt.put(table_key(&a, 1), Entry { pn: 0, dn: INF, best: BEST, width: 255, work: 50 });
    let plain = tmp("unc-plain.bin");
    let s = tt.save_proofs_with(&plain, SaveOpts::default()).unwrap();
    assert!(s.complete && s.uncertified == 0, "{s:?}");
    let r = Table::with_bytes(1 << 20).load_proofs_with(&plain, LoadOpts::default()).unwrap();
    assert_eq!(r.uncertified, 0, "{r}");
    tt.mark_uncertified(PROOFS_TRANSFER);
    assert_eq!(tt.uncertified(), PROOFS_TRANSFER);
    let marked = tmp("unc-transfer.bin");
    let s = tt.save_proofs_with(&marked, SaveOpts::default()).unwrap();
    assert!(s.complete && s.uncertified == PROOFS_TRANSFER, "{s:?}");
    // refused, by default and with any_epoch, and nothing reaches the table
    let t2 = Table::with_bytes(1 << 20);
    for o in [LoadOpts::default(), any_epoch()] {
        let e = t2.load_proofs_with(&marked, o).unwrap_err();
        assert!(e.to_string().contains("not certified") && e.to_string().contains("--zone-transfer"), "{e}");
    }
    assert_eq!(t2.census(usize::MAX), (0, 0, 0));
    assert_eq!(t2.uncertified(), 0);
    let r = t2.load_proofs_with(&marked, LoadOpts { uncertified: true, ..LoadOpts::default() }).unwrap();
    assert!(r.stored == 1 && r.uncertified == PROOFS_TRANSFER && r.complete, "{r}");
    assert!(r.to_string().contains("UNCERTIFIED"), "{r}");
    assert_eq!(t2.uncertified(), PROOFS_TRANSFER);
    // passed on, and the marks add up
    t2.mark_uncertified(PROOFS_VCT_ZONES);
    let again = tmp("unc-both.bin");
    assert_eq!(t2.save_proofs_with(&again, SaveOpts::default()).unwrap().uncertified, PROOFS_TRANSFER | PROOFS_VCT_ZONES);
    let t3 = Table::with_bytes(1 << 20);
    let e = t3.load_proofs_with(&again, LoadOpts::default()).unwrap_err();
    assert!(e.to_string().contains("--threat"), "{e}");
    let r = t3.load_proofs_with(&again, LoadOpts { uncertified: true, ..LoadOpts::default() }).unwrap();
    assert_eq!(r.uncertified, PROOFS_TRANSFER | PROOFS_VCT_ZONES);
    assert_eq!(t3.uncertified(), PROOFS_TRANSFER | PROOFS_VCT_ZONES);
    for f in [&plain, &marked, &again] {
        let _ = std::fs::remove_file(f);
    }
}
