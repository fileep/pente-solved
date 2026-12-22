//! Hygiene (R0) with an ad hoc whitelist (`--strict-whitelist FILE` naming another list than the reviewed
//! native/strict-whitelist.txt): it admits untagged files, and the run's files then carry adhoc-whitelist, so only
//! the reviewed list yields strict outputs. The gate is built by `Gate::new`, as `main` builds it (`hygiene::init`),
//! not `Gate::with_whitelist`. One test: the gate is process-wide (`hygiene::set_for_test`, once per binary).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::hygiene::*;

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-hyg-adhoc-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|c| parse_cell(c).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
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

/// An untagged (legacy-looking) proofs file holding one proof of work `work`.
fn untagged(work: u32, name: &str) -> String {
    let tt = Table::with_bytes(1 << 20);
    tt.put(table_key(&pos("K10 C3 L10 C5 J10 C7"), 1), Entry { pn: 0, dn: INF, best: idx(6, 12) as u16, width: 255, work });
    let p = tmp(name);
    tt.save_proofs_with(&p, SaveOpts::default()).unwrap();
    retag(&p, 0);
    p
}

#[test]
fn adhoc_whitelist() {
    assert_eq!(run_mode(), 0);
    // the reviewed list, found from the test's exe or directory, is no ad hoc list, by default or named explicitly
    let reviewed = default_whitelist_path().expect("native/strict-whitelist.txt above the test's exe or directory");
    let w = Gate::new(false, None).whitelist().clone().unwrap();
    assert!(!w.adhoc && w.len() > 0, "{w:?}");
    let w = Gate::new(false, Some(reviewed.clone())).whitelist().clone().unwrap();
    assert!(!w.adhoc, "the reviewed list named by --strict-whitelist is not ad hoc");
    // another list is
    let listed = untagged(5, "listed.bin");
    let unlisted = untagged(9, "unlisted.bin");
    let wl = tmp("wl.txt");
    std::fs::write(&wl, format!("# an ad hoc list\n{}  listed.bin  test\n", pente_core::sha256::hex(&pente_core::sha256::file(&listed).unwrap()))).unwrap();
    let g = Gate::new(false, Some(wl.clone()));
    let w = g.whitelist().clone().unwrap();
    assert!(w.adhoc && w.len() == 1, "{w:?}");
    assert!(set_for_test(g), "the gate was installed already");
    // a file it lists: admitted, and the table's files are tagged adhoc-whitelist (not strict)
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&listed, LoadOpts::default()).unwrap();
    assert_eq!(r.admit, Admit { bits: ADHOC_WHITELIST, whitelisted: true, ..Admit::default() });
    assert!(r.to_string().contains("an ad hoc list: this run's files are tagged adhoc-whitelist"), "{r}");
    assert_eq!(t.save_mode(), 0x0201);
    assert!(whitelist_note().is_some_and(|n| n.ends_with("(ad hoc)")), "{:?}", whitelist_note());
    let out = tmp("out.bin");
    assert_eq!(t.save_proofs_with(&out, SaveOpts::default()).unwrap().mode, 0x0201);
    // a strict run refuses that output (the taint names its cause), and any file the list does not name
    let e = Table::with_bytes(1 << 20).load_proofs_with(&out, LoadOpts::default()).unwrap_err().to_string();
    assert!(e.contains("made from untagged inputs that the reviewed strict whitelist did not establish (adhoc-whitelist"), "{e}");
    let e = Table::with_bytes(1 << 20).load_proofs_with(&unlisted, LoadOpts::default()).unwrap_err().to_string();
    assert!(e.contains("not on the strict whitelist") && e.contains("wl.txt"), "{e}");
    for f in [&listed, &unlisted, &wl, &out] {
        let _ = std::fs::remove_file(f);
    }
}
