//! Infinite-board mode (src/ib.rs; lab idea B1): lattice-canonical keys and reply merging. One process-wide option
//! set for this test binary (`ib::set_for_test`).
use pente_core::board::*;
use pente_core::ib;

fn setup() {
    let _ = ib::set_for_test(ib::IbOpts { near: 3, lattice: true, ..Default::default() });
    assert!(ib::lattice());
}

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|x| parse_cell(x).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

#[test]
fn near_mirror_replies_merge() {
    setup();
    // symmetric about column J, not about K10: the board stabilizer is trivial, the lattice one is not
    let p = pos("K10 J11 H10 J10 J9");
    assert_eq!(p.to_move, 2);
    assert_eq!(p.stabilizer().len(), 1);
    assert_eq!(ib::stabilizer(&p).len(), 2);
    let rs = pente_core::ptree::sym_replies(&p);
    let has = |c: &str| rs.contains(&(parse_cell(c).unwrap() as u16));
    for (a, b) in [("H8", "K8"), ("G11", "L11")] {
        assert!(has(a) != has(b), "{a} and {b} merge into one class");
        let (mut qa, mut qb) = (p.clone(), p.clone());
        qa.make(parse_cell(a).unwrap());
        qb.make(parse_cell(b).unwrap());
        assert_eq!(qa.tkey(), qb.tkey());
        assert_ne!(qa.canon_key(), qb.canon_key());
    }
    // --near 3: nothing farther than 3 from a stone
    assert!(rs.iter().all(|&c| ib::is_near(&p, c as usize, 3)));
    assert!(!has("A1") && !has("K3"));
}

#[test]
fn translates_share_keys_and_moves_map_back() {
    setup();
    let a = pos("K10 J11 H10 J9 J10");
    let b = pos("K10 K11 L10 K9 J10");
    let c = pos("K10 J11 H10 J9 J12");
    assert_eq!(a.tkey(), b.tkey());
    assert_ne!(a.tkey(), c.tkey());
    for p in [&a, &b, &c] {
        for &m in &tables().onboard {
            let k = ib::to_canon(p, m, u16::MAX);
            if k != u16::MAX {
                assert_eq!(ib::from_canon(p, k, u16::MAX), m);
            }
        }
    }
    // the same canonical move means the same move up to the translation
    let m = parse_cell("G12").unwrap() as u16;
    assert_eq!(ib::from_canon(&b, ib::to_canon(&a, m, u16::MAX), u16::MAX), parse_cell("H12").unwrap() as u16);
}

#[test]
fn centre_representative_and_near_mask() {
    setup();
    // the J12 screen root: mirror-symmetric about column J; G10 and L10 are one class
    let p = pos("K10 J11 H10 J12 J10");
    let st = ib::stabilizer(&p);
    assert_eq!(st.len(), 2);
    let (g10, l10) = (parse_cell("G10").unwrap(), parse_cell("L10").unwrap());
    assert_eq!(ib::rep(&st, g10), ib::rep(&st, l10));
    assert_eq!(ib::rep_centre(&st, g10), l10, "L10 is nearer K10 than G10");
    assert_eq!(ib::rep_centre(&st, l10), l10);
    // the mask agrees with the distance test: every stone (d 4), the last two moves (d 2)
    let m = ib::near_mask(&p, 4, 0).unwrap();
    for &c in &tables().onboard {
        let c = c as usize;
        assert_eq!(m[c], p.stones[..p.n_stones].iter().any(|&s| cheb(s as usize, c) <= 4));
    }
    let m = ib::near_mask(&p, 2, 2).unwrap();
    let (j12, j10) = (parse_cell("J12").unwrap(), parse_cell("J10").unwrap());
    for &c in &tables().onboard {
        let c = c as usize;
        assert_eq!(m[c], cheb(j12, c) <= 2 || cheb(j10, c) <= 2);
    }
    assert!(ib::near_mask(&p, 3, 0).is_none());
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

/// Hygiene: an infinite-board process salts the move cache (`ib::mc_salt`: nonzero, odd, below 2^58 so the shared
/// cache's shard `key >> 58` is unchanged), saves its proofs tagged non-strict (near, near-all, lattice,
/// lattice-keys: 0x0037), refuses a tagged board-key file (rule K) whatever the gate, and loads an untagged file
/// (no key family on record), tainting.
#[test]
fn hygiene_salt_and_tag() {
    setup();
    let s = ib::mc_salt();
    assert!(s != 0 && s & 1 == 1 && s < 1 << 58, "{s:#x}");
    assert_eq!(pente_core::hygiene::run_mode(), 0x0036);
    let tt = pente_core::dfpn::Table::with_bytes(1 << 20);
    assert_eq!(tt.save_mode(), 0x0037);
    let p = std::env::temp_dir().join(format!("pente-ib-lattice-{}-tag.bin", std::process::id())).to_string_lossy().into_owned();
    tt.put(pente_core::dfpn::table_key(&pos("K10 J11"), 1), pente_core::dfpn::Entry { pn: 0, dn: pente_core::dfpn::INF, best: pente_core::dfpn::NOMOVE, width: 255, work: 3 });
    let r = tt.save_proofs_with(&p, Default::default()).unwrap();
    assert_eq!(r.mode, 0x0037);
    assert_eq!(std::fs::read(&p).unwrap()[14..16], [0x37, 0]);
    // the same keys load back (same family)
    let t2 = pente_core::dfpn::Table::with_bytes(1 << 20);
    assert_eq!(t2.load_proofs_with(&p, Default::default()).unwrap().mode, Some(0x0037));
    assert_eq!(t2.save_mode(), 0x0037);
    // a file tagged with board-canonical keys (a merge-only run's, near and lattice: 0x0013): refused, nothing loaded
    retag(&p, 0x0013);
    let t3 = pente_core::dfpn::Table::with_bytes(1 << 20);
    let e = t3.load_proofs_with(&p, Default::default()).unwrap_err().to_string();
    assert!(e.contains("holds board-canonical table keys and this run uses lattice-canonical ones"), "{e}");
    assert_eq!((t3.census(1 << 16), t3.taint()), ((0, 0, 0), 0));
    // an untagged file records no key family: it loads, and taints as an untagged input
    retag(&p, 0);
    let t4 = pente_core::dfpn::Table::with_bytes(1 << 20);
    let r = t4.load_proofs_with(&p, Default::default()).unwrap();
    assert_eq!((r.mode, r.stored), (None, 1));
    assert_eq!(t4.save_mode(), 0x0137);
    let _ = std::fs::remove_file(&p);
}

/// Hygiene (task item 5): the salt reaches the move cache's keys (`Dfpn::mc_key`, through `mc_ib`), and a
/// board-mode stretch (`ib::set_board`: `--near` off on the thread, order.rs's clean probes) keys its lists apart
/// from the infinite-board ones. Each `Dfpn` is made and used inside its own stretch (the invariant `gen_moves`
/// asserts in debug builds).
#[test]
fn hygiene_salt_reaches_move_cache_keys() {
    setup();
    let tt = pente_core::dfpn::Table::with_bytes(1 << 20);
    let p = pos("K10 J11 H10");
    let ib_salt = ib::mc_salt();
    let k_ib = pente_core::dfpn::Dfpn::new(&tt, 1, pente_core::prove::ProveOpts::default()).move_cache_key(&p);
    let prev = ib::set_board(true);
    let board_salt = ib::mc_salt();
    let k_board = pente_core::dfpn::Dfpn::new(&tt, 1, pente_core::prove::ProveOpts::default()).move_cache_key(&p);
    ib::set_board(prev);
    assert!(ib_salt != 0 && board_salt != 0 && ib_salt != board_salt, "{ib_salt:#x} {board_salt:#x}");
    assert_eq!(k_ib ^ p.keys[0], ib_salt);
    assert_eq!(k_board ^ p.keys[0], board_salt);
    // back outside the stretch: the infinite-board salt again
    assert_eq!(pente_core::dfpn::Dfpn::new(&tt, 1, pente_core::prove::ProveOpts::default()).move_cache_key(&p), k_ib);
}
