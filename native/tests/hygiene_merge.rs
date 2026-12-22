//! Hygiene (R0) in a merge-only infinite-board run (`--near 2 --near-quiet --lattice-sym --lattice-merge-only`, the
//! farm's mode: board-canonical table keys, tag 0x0013): the key family of a loaded file or resumed tree
//! (`LATTICE_KEYS`) is never taint, so this run's files never claim lattice-canonical keys they do not hold. One
//! process-wide option set for this test binary (`ib::set_for_test`); no gate (an infinite-board run loads anything).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::hygiene::*;
use pente_core::ptree::*;

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-hyg-merge-{}-{name}", std::process::id())).to_string_lossy().into_owned()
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

#[test]
fn key_family_is_no_taint() {
    assert!(pente_core::ib::set_for_test(pente_core::ib::IbOpts { near: 2, near_quiet: true, lattice: true, merge_only: true, ..Default::default() }));
    assert_eq!(run_mode(), NEAR | LATTICE);
    let text = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap().to_text();
    assert!(text.contains("\nmode 0x0013 near,lattice\n"), "{text}");
    // trees grown with lattice-canonical keys (--lattice-sym without --lattice-merge-only), resumed here: their
    // lattice assumption joins, their key family does not
    for (line, bits) in [("mode 0x0033 near,lattice,lattice-keys", 0x0012), ("mode 0x0031 lattice,lattice-keys", 0x0010)] {
        let lk = text.replace("mode 0x0013 near,lattice", line);
        let mut t = Tree::from_text(&lk, TreeOpts::default()).unwrap();
        assert_eq!(t.mode, 0x0013, "{line}: what the tree saves before the resume decides");
        let tt = Table::with_bytes(1 << 20);
        let a = t.resume_hygiene(lk.as_bytes(), &tt, false).unwrap();
        assert_eq!(a.bits, bits, "{line}");
        assert_eq!((t.mode, tt.taint(), tt.save_mode()), (0x0013, bits, 0x0013), "{line}");
        assert!(t.to_text().contains("\nmode 0x0013 near,lattice\n"), "{line}");
        // the run's proofs (board keys) are saved tagged so, without the lattice-keys bit
        tt.put(table_key(&pos("K10 J11"), 1), Entry { pn: 0, dn: INF, best: NOMOVE, width: 255, work: 3 });
        let pp = tmp("t-proofs.bin");
        let r = save_tree_proofs(&tt, &pp, false, 1).unwrap();
        assert_eq!(r.mode, 0x0013, "{line}");
        assert_eq!(std::fs::read(&pp).unwrap()[14..16], [0x13, 0], "{line}");
        // ... so they load back into a merge-only run (rule K: the same family)
        let t2 = Table::with_bytes(1 << 20);
        assert_eq!(t2.load_proofs_with(&pp, LoadOpts::default()).unwrap().stored, 1, "{line}");
        assert_eq!(t2.save_mode(), 0x0013);
        let _ = std::fs::remove_file(&pp);
        let _ = std::fs::remove_file(format!("{pp}.meta"));
    }
    // a proofs file holding lattice-canonical keys: refused (rule K); a hints table takes it, noting the assumptions
    let tt = Table::with_bytes(1 << 20);
    tt.put(table_key(&pos("K10 J11"), 1), Entry { pn: 0, dn: INF, best: NOMOVE, width: 255, work: 3 });
    let pp = tmp("lk.bin");
    tt.save_proofs_with(&pp, SaveOpts::default()).unwrap();
    retag(&pp, 0x0033);
    let t3 = Table::with_bytes(1 << 20);
    let e = t3.load_proofs_with(&pp, LoadOpts::default()).unwrap_err().to_string();
    assert!(e.contains("holds lattice-canonical table keys and this run uses board-canonical ones"), "{e}");
    assert_eq!((t3.census(1 << 16), t3.taint()), ((0, 0, 0), 0));
    let th = Table::with_bytes(1 << 20);
    th.load_proofs_with(&pp, LoadOpts { hints_only: true, ..LoadOpts::default() }).unwrap();
    assert_eq!((th.taint(), th.save_mode()), (0x0012, 0x0013));
    let _ = std::fs::remove_file(&pp);
}
