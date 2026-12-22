//! Hygiene (R0) default deny: a strict run's gate (no infinite-board options, no --allow-nonstrict-inputs) on
//! every kind of proofs file. One test: the gate is process-wide (`hygiene::set_for_test`, once per binary).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::hygiene::*;
use pente_core::ptree::*;

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-hyg-gate-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|c| parse_cell(c).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

const BEST: u16 = idx(6, 12) as u16;
const POSITIONS: [&str; 3] = ["K10 C3 L10 C5 J10 C7", "K10 C3 L10 C5 J10", "K10 C3 L10"];

fn table(work: u32) -> Table {
    let tt = Table::with_bytes(1 << 20);
    for (i, m) in POSITIONS.iter().enumerate() {
        tt.put(table_key(&pos(m), 1), Entry { pn: 0, dn: INF, best: BEST, width: 255, work: work + i as u32 });
    }
    tt
}

fn fmix64(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^ (h >> 33)
}

/// Rewrites a format 3 file's mode tag and checksum (as tests/hygiene_tags.rs).
fn retag(path: &str, tag: u16) {
    let mut b = std::fs::read(path).unwrap();
    b[14..16].copy_from_slice(&tag.to_le_bytes());
    let n = (b.len() - 32) / 15;
    let mut h = fmix64(0x9e37_79b9_7f4a_7c15 ^ u64::from_le_bytes(b[8..16].try_into().unwrap()));
    for i in 0..n {
        let r = &b[16 + i * 15..16 + (i + 1) * 15];
        let a = u64::from_le_bytes(r[..8].try_into().unwrap());
        let mut x = [0u8; 8];
        x[..7].copy_from_slice(&r[8..]);
        h = fmix64(fmix64(h ^ a).wrapping_add(u64::from_le_bytes(x)) ^ 0x5851_f42d_4c95_7f2d);
    }
    let l = b.len();
    b[l - 8..].copy_from_slice(&h.to_le_bytes());
    std::fs::write(path, b).unwrap();
}

fn save(tt: &Table, name: &str) -> String {
    let p = tmp(name);
    tt.save_proofs_with(&p, SaveOpts::default()).unwrap();
    p
}

fn sha(p: &str) -> [u8; 32] {
    pente_core::sha256::file(p).unwrap()
}

/// Format 1 / 2 records (key, best move) of the three positions (attacker 1).
fn records10(salted: bool) -> Vec<u8> {
    let mut b = Vec::new();
    for m in POSITIONS {
        let k = if salted { table_key(&pos(m), 1) } else { pos(m).canon_key() };
        b.extend_from_slice(&k.to_le_bytes());
        b.extend_from_slice(&BEST.to_le_bytes());
    }
    b
}

#[test]
fn strict_gate() {
    assert_eq!(run_mode(), 0);
    // the files: a strict one, an untagged whitelisted one, an untagged unlisted one, a non-strict one, and
    // format 1 / 2 files (whitelisted / not)
    let strict = save(&table(10), "strict.bin");
    let listed = save(&table(20), "listed.bin");
    retag(&listed, 0);
    let unlisted = save(&table(30), "unlisted.bin");
    retag(&unlisted, 0);
    let explore = save(&table(40), "explore.bin");
    retag(&explore, 0x0013);
    let f1 = tmp("f1.bin");
    std::fs::write(&f1, records10(false)).unwrap();
    let f2 = tmp("f2.bin");
    std::fs::write(&f2, [b"PNPROOF\x02".as_slice(), &records10(true)].concat()).unwrap();
    // tree files as a build before mode tags wrote them (no mode line): one listed, one not
    let untag = |t: &Tree| t.to_text().replace("mode 0x0001 strict\n", "");
    let old_tree = untag(&Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap());
    let old_tree2 = untag(&Tree::new(&[CENTER, parse_cell("L11").unwrap()], false, 1, TreeOpts::default()).unwrap());
    assert!(!old_tree.contains("\nmode ") && old_tree != old_tree2);
    let text = format!(
        "# test whitelist\n{}  listed.bin  a legacy strict file\n{}  f2.bin  format 2\n{}  t.txt  a legacy tree\n",
        pente_core::sha256::hex(&sha(&listed)),
        pente_core::sha256::hex(&sha(&f2)).to_uppercase(),
        pente_core::sha256::hex(&pente_core::sha256::digest(old_tree.as_bytes()))
    );
    let wl = Whitelist::parse(&text, "test-wl.txt", false);
    assert!(set_for_test(Gate::with_whitelist(false, wl)), "the gate was installed already");
    let lo = LoadOpts::default();

    // a tagged strict file loads, untainted
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&strict, lo).unwrap();
    assert_eq!((r.mode, r.stored, r.admit), (Some(1), 3, Admit::default()));
    assert_eq!(t.save_mode(), 0x0001);

    // an untagged file not on the whitelist: refused, nothing loaded
    let t = Table::with_bytes(1 << 20);
    let e = t.load_proofs_with(&unlisted, lo).unwrap_err();
    assert_eq!(e.kind(), std::io::ErrorKind::InvalidData);
    let m = e.to_string();
    assert!(m.contains(&pente_core::sha256::hex(&sha(&unlisted))) && m.contains("test-wl.txt") && m.contains("not on the strict whitelist"), "{m}");
    assert_eq!(t.census(1 << 16), (0, 0, 0));
    assert_eq!(t.taint(), 0);

    // an untagged whitelisted file (hashed on the load's first pass): loads, and the next save is strict
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&listed, lo).unwrap();
    assert!(r.admit.whitelisted && !r.admit.allowed && r.mode.is_none() && r.stored == 3, "{r}");
    assert!(r.to_string().contains("strict by the whitelist test-wl.txt"), "{r}");
    let out = save(&t, "out.bin");
    assert_eq!(std::fs::read(&out).unwrap()[14..16], [1, 0]);
    assert!(whitelist_note().is_some_and(|n| n.ends_with("test-wl.txt")));

    // a non-strict file: refused
    let t = Table::with_bytes(1 << 20);
    let m = t.load_proofs_with(&explore, lo).unwrap_err().to_string();
    assert!(m.contains("infinite-board assumptions (near, lattice)") && m.contains("--allow-nonstrict-inputs"), "{m}");
    assert_eq!(t.census(1 << 16), (0, 0, 0));
    // ... but a hints table takes it (the checker re-proves whatever the hints propose)
    let (_h, rd) = pente_core::unfold::Hints::load_table(&[explore.as_str(), unlisted.as_str()], 1 << 20, false).unwrap();
    assert_eq!(rd[0].stored, 3);

    // format 1 (legacy loader): not whitelisted, refused
    let t = Table::with_bytes(1 << 20);
    let m = t.load_proofs_legacy(&f1, 1).unwrap_err().to_string();
    assert!(m.contains("not on the strict whitelist"), "{m}");
    assert_eq!(t.census(1 << 16), (0, 0, 0));
    // format 2, whitelisted (upper-case hex in the list), with an assumed epoch: loads
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&f2, LoadOpts { assume_epoch: Some(PROOF_EPOCH), ..lo }).unwrap();
    assert!(r.admit.whitelisted && r.stored == 3, "{r}");
    assert_eq!(t.save_mode(), 0x0001);
    // the same format 2 file when not whitelisted (another table, the unlisted bytes): refused
    let f2b = tmp("f2b.bin");
    let mut b = std::fs::read(&f2).unwrap();
    b.extend_from_slice(&records10(true)[..10]);
    std::fs::write(&f2b, b).unwrap();
    let m = Table::with_bytes(1 << 20).load_proofs_with(&f2b, LoadOpts { assume_epoch: Some(PROOF_EPOCH), ..lo }).unwrap_err().to_string();
    assert!(m.contains("not on the strict whitelist"), "{m}");

    // a tree file's gate (dfpn-tree --resume): a non-strict tree is refused, an untagged one by its bytes' hash
    let g = gate();
    assert!(check_input(g, run_mode(), "tree file", false, Some(0x0013), &mut || unreachable!()).is_err());
    assert!(check_input(g, run_mode(), "tree file", false, None, &mut || Ok([3u8; 32])).is_err());
    assert!(check_input(g, run_mode(), "tree file", false, None, &mut || Ok(sha(&listed))).unwrap().whitelisted);


    // dfpn-tree --resume (`Tree::resume_hygiene`, what cmds8.rs runs): the listed legacy tree resumes strict and
    // untainted (it saved 0x0101 until then)
    let tt = Table::with_bytes(1 << 20);
    let mut t = Tree::from_text(&old_tree, TreeOpts::default()).unwrap();
    assert_eq!((t.file_mode, t.mode), (None, 0x0101));
    let a = t.resume_hygiene(old_tree.as_bytes(), &tt, false).unwrap();
    assert_eq!(a, Admit { whitelisted: true, ..Admit::default() });
    assert_eq!((t.mode, tt.taint(), tt.uncertified(), tt.save_mode()), (0x0001, 0, 0, 0x0001));
    // an unlisted legacy tree and a non-strict one: refused, the tree and the table as they were
    let mut t = Tree::from_text(&old_tree2, TreeOpts::default()).unwrap();
    let e = t.resume_hygiene(old_tree2.as_bytes(), &tt, false).unwrap_err();
    assert!(e.contains("untagged tree file") && e.contains("not on the strict whitelist"), "{e}");
    assert_eq!((t.mode, tt.taint()), (0x0101, 0));
    let new_tree = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap().to_text();
    let ib_tree = new_tree.replace("mode 0x0001 strict", "mode 0x0013 near,lattice");
    let mut t = Tree::from_text(&ib_tree, TreeOpts::default()).unwrap();
    let e = t.resume_hygiene(ib_tree.as_bytes(), &tt, false).unwrap_err();
    assert!(e.contains("tree file made under infinite-board assumptions (near, lattice)"), "{e}");
    assert_eq!(tt.taint(), 0);
    // a strict tree resting on Gomoku mode (its `uncertified` line): refused without --load-proofs-uncertified ...
    let mut tg = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap();
    tg.uncertified = PROOFS_GOMOKU;
    let g_text = tg.to_text();
    let tt = Table::with_bytes(1 << 20);
    let mut t = Tree::from_text(&g_text, TreeOpts::default()).unwrap();
    let e = t.resume_hygiene(g_text.as_bytes(), &tt, false).unwrap_err();
    assert!(e.contains("not certified (Gomoku mode, --gomoku)") && e.contains("--load-proofs-uncertified"), "{e}");
    assert_eq!((tt.uncertified(), tt.taint()), (0, 0));
    // ... with it, the table is marked and its proofs file says so
    let a = t.resume_hygiene(g_text.as_bytes(), &tt, true).unwrap();
    assert_eq!((a, t.mode, tt.uncertified()), (Admit::default(), 0x0001, PROOFS_GOMOKU));
    let gp = tmp("gomoku-proofs.bin");
    let r = save_tree_proofs(&tt, &gp, false, 1).unwrap();
    assert_eq!((r.uncertified, r.mode), (PROOFS_GOMOKU, 0x0001));
    let gb = std::fs::read(&gp).unwrap();
    assert_eq!((gb[12] & PROOFS_UNCERTIFIED, &gb[14..16]), (PROOFS_GOMOKU, [1u8, 0].as_slice()));
    // ... and a run whose own jobs are in Gomoku mode takes it without the flag
    let mut go = TreeOpts::default();
    go.job.gomoku = 1;
    let tt = Table::with_bytes(1 << 20);
    let mut t = Tree::from_text(&g_text, go).unwrap();
    t.resume_hygiene(g_text.as_bytes(), &tt, false).unwrap();
    assert_eq!(tt.uncertified(), PROOFS_GOMOKU);

    for f in [&strict, &listed, &unlisted, &explore, &f1, &f2, &f2b, &out, &gp] {
        let _ = std::fs::remove_file(f);
    }
    let _ = std::fs::remove_file(format!("{gp}.meta"));
}
