//! Hygiene (R0) with `--allow-nonstrict-inputs`: a strict run loads non-strict and unlisted untagged files, and its
//! files carry their taint. One test: the gate is process-wide (`hygiene::set_for_test`, once per binary).
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::hygiene::*;

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-hyg-allow-{}-{name}", std::process::id())).to_string_lossy().into_owned()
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

fn file(work: u32, name: &str, tag: u16) -> String {
    let tt = Table::with_bytes(1 << 20);
    tt.put(table_key(&pos("K10 C3 L10 C5 J10 C7"), 1), Entry { pn: 0, dn: INF, best: idx(6, 12) as u16, width: 255, work });
    let p = tmp(name);
    tt.save_proofs_with(&p, SaveOpts::default()).unwrap();
    retag(&p, tag);
    p
}


/// Format 1 / 2 records (key, best move) of one position (attacker 1): format 1 holds canonical keys, format 2
/// salted table keys.
fn records10(salted: bool) -> Vec<u8> {
    let p = pos("K10 C3 L10 C5 J10 C7");
    let k = if salted { table_key(&p, 1) } else { p.canon_key() };
    [k.to_le_bytes().as_slice(), &(idx(6, 12) as u16).to_le_bytes()].concat()
}

#[test]
fn allow_gate() {
    let listed = file(5, "listed.bin", 0);
    let text = format!("{}  listed.bin\n", pente_core::sha256::hex(&pente_core::sha256::file(&listed).unwrap()));
    assert!(set_for_test(Gate::with_whitelist(true, Whitelist::parse(&text, "test-wl.txt", false))));
    let explore = file(7, "explore.bin", 0x0013);
    let unlisted = file(9, "unlisted.bin", 0);
    // a non-strict file loads, admitted by the flag, and taints
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&explore, LoadOpts::default()).unwrap();
    assert_eq!(r.admit, Admit { bits: 0x0012, allowed: true, ..Admit::default() });
    assert!(r.to_string().contains("--allow-nonstrict-inputs"), "{r}");
    assert_eq!(t.save_mode(), 0x0013);
    // an untagged unlisted file: loaded, tainted as an untagged input
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&unlisted, LoadOpts::default()).unwrap();
    assert_eq!(r.admit, Admit { bits: UNTAGGED_INPUT, allowed: true, ..Admit::default() });
    assert_eq!(t.save_mode(), 0x0101);
    // a listed one: strict, no taint, even with the flag
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&listed, LoadOpts::default()).unwrap();
    assert_eq!(r.admit, Admit { whitelisted: true, ..Admit::default() });
    assert_eq!(t.save_mode(), 0x0001);
    // format 2 and format 1 files (untagged, not listed): loaded, tainted as untagged inputs
    let f2 = tmp("f2.bin");
    std::fs::write(&f2, [b"PNPROOF\x02".as_slice(), &records10(true)].concat()).unwrap();
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&f2, LoadOpts { assume_epoch: Some(PROOF_EPOCH), ..LoadOpts::default() }).unwrap();
    assert_eq!((r.format, r.stored, r.admit), (2, 1, Admit { bits: UNTAGGED_INPUT, allowed: true, ..Admit::default() }));
    assert_eq!(t.save_mode(), 0x0101);
    let f1 = tmp("f1.bin");
    std::fs::write(&f1, records10(false)).unwrap();
    let t = Table::with_bytes(1 << 20);
    assert_eq!(t.load_proofs_legacy(&f1, 1).unwrap(), 1);
    assert_eq!((t.taint(), t.save_mode()), (UNTAGGED_INPUT, 0x0101));
    // the flag never admits a tag this build does not know, nor another key family
    retag(&explore, 0x0401);
    assert!(Table::with_bytes(1 << 20).load_proofs_with(&explore, LoadOpts::default()).is_err());
    retag(&explore, 0x0031);
    assert!(Table::with_bytes(1 << 20).load_proofs_with(&explore, LoadOpts::default()).is_err());
    for f in [&listed, &explore, &unlisted, &f1, &f2] {
        let _ = std::fs::remove_file(f);
    }
}
