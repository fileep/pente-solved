//! Hygiene (R0) mode tags without a gate (library use: no deny, the taint still applies): what proofs files,
//! tree files and .meta sidecars record, the taint union, proofs-diff's tag rules, and the flag lists that must stay
//! in sync with ib.rs.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::hygiene::*;
use pente_core::ib::IbOpts;
use pente_core::ptree::*;

fn tmp(name: &str) -> String {
    std::env::temp_dir().join(format!("pente-hyg-tags-{}-{name}", std::process::id())).to_string_lossy().into_owned()
}

fn pos(moves: &str) -> Position {
    let mv: Vec<usize> = moves.split(' ').map(|c| parse_cell(c).unwrap()).collect();
    Position::from_moves(&mv, false).unwrap()
}

const BEST: u16 = idx(6, 12) as u16;
const POSITIONS: [&str; 4] = ["K10 C3 L10 C5 J10 C7", "K10 C3 L10 C5 J10", "K10 C3 L10", "K10 D4 L11 C5"];

/// A table holding proofs of `POSITIONS[i]` (attacker 1) with work `w` for each (i, w).
fn table_of(entries: &[(usize, u32)]) -> Table {
    let tt = Table::with_bytes(1 << 20);
    for &(i, w) in entries {
        tt.put(table_key(&pos(POSITIONS[i]), 1), Entry { pn: 0, dn: INF, best: BEST, width: 255, work: w });
    }
    tt
}

/// A table holding proofs under synthetic keys `from..to` with work `work + i % 7` (many records, so that
/// proofs-diff infers each file's table size exactly: 2^13 buckets).
fn table_n(from: u64, to: u64, work: u32) -> Table {
    let tt = Table::with_bytes(1 << 20);
    for i in from..to {
        let mut k = i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        k ^= k >> 29;
        k = k.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        k ^= k >> 32;
        tt.put(k, Entry { pn: 0, dn: INF, best: BEST, width: 255, work: work + (i % 7) as u32 });
    }
    tt
}

fn save(tt: &Table, name: &str) -> String {
    let p = tmp(name);
    tt.save_proofs_with(&p, SaveOpts::default()).unwrap();
    p
}

fn fmix64(mut h: u64) -> u64 {
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h = h.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    h ^ (h >> 33)
}

/// Rewrites a format 3 file's mode tag and its checksum (the format's checksum chain, re-implemented here so the
/// library exports no tag rewriter).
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

fn tag_of(path: &str) -> u16 {
    let b = std::fs::read(path).unwrap();
    u16::from_le_bytes([b[14], b[15]])
}

fn load(tt: &Table, path: &str) -> std::io::Result<ProofsLoaded> {
    tt.load_proofs_with(path, LoadOpts::default())
}

/// Format 1 / 2 records (key, best move) of one position (attacker 1): format 1 holds canonical keys, format 2
/// salted table keys.
fn records10(salted: bool) -> Vec<u8> {
    let p = pos("K10 C3 L10 C5 J10 C7");
    let k = if salted { table_key(&p, 1) } else { p.canon_key() };
    [k.to_le_bytes().as_slice(), &(idx(6, 12) as u16).to_le_bytes()].concat()
}

/// Files record the mode tag; loads carry it; the saved tag is the union of the run's mode and every load's bits.
#[test]
fn tags_round_trip_and_taint() {
    assert_eq!(pente_core::ib::mc_salt(), 0, "a strict process salts no move-cache key");
    let tt = table_of(&[(0, 10), (1, 11), (2, 12), (3, 13)]);
    assert_eq!(tt.save_mode(), TAGGED);
    let p = tmp("a.bin");
    let s = tt.save_proofs_with(&p, SaveOpts::default()).unwrap();
    assert_eq!(s.mode, 0x0001);
    let b = std::fs::read(&p).unwrap();
    assert_eq!(&b[14..16], &[1, 0], "a strict file is tagged 0x0001");
    let t2 = Table::with_bytes(1 << 20);
    let r = load(&t2, &p).unwrap();
    assert_eq!((r.mode, r.stored), (Some(1), 4));
    assert_eq!(t2.save_mode(), 0x0001);
    // an untagged (legacy) file loads, and taints
    retag(&p, 0);
    let t3 = Table::with_bytes(1 << 20);
    let r = load(&t3, &p).unwrap();
    assert_eq!((r.mode, r.stored), (None, 4));
    assert_eq!(t3.save_mode(), 0x0101);
    let p3 = save(&t3, "a3.bin");
    assert_eq!(tag_of(&p3), 0x0101);
    // non-strict files: the union of their bits
    let q = save(&table_of(&[(0, 20)]), "q.bin");
    retag(&p, 0x0013);
    retag(&q, 0x0041);
    let t4 = Table::with_bytes(1 << 20);
    assert_eq!(load(&t4, &p).unwrap().mode, Some(0x0013));
    assert_eq!(load(&t4, &q).unwrap().mode, Some(0x0041));
    assert_eq!(t4.taint(), 0x0052);
    let p4 = save(&t4, "a4.bin");
    assert_eq!(tag_of(&p4), 0x0053);
    // a taint mark loads on: 0x0101 in, 0x0101 out
    let t5 = Table::with_bytes(1 << 20);
    load(&t5, &p3).unwrap();
    assert_eq!(t5.save_mode(), 0x0101);
    // unknown or reserved bits, or bits without TAGGED: refused by every run
    for bad in [0x0401u16, 0x8001, 0x0002, 0x0012] {
        retag(&p, bad);
        let t = Table::with_bytes(1 << 20);
        let e = load(&t, &p).unwrap_err();
        assert!(e.to_string().contains("header this prover does not know"), "{bad:#x}: {e}");
        assert_eq!(t.taint(), 0);
    }
    // rule K, whatever the gate: lattice-canonical keys do not load into a board-key run
    retag(&p, 0x0031);
    let t = Table::with_bytes(1 << 20);
    let e = load(&t, &p).unwrap_err();
    assert!(e.to_string().contains("lattice-canonical table keys"), "{e}");
    assert_eq!(t.census(1 << 16), (0, 0, 0), "a refused file left records");
    // a hints-only table skips the deny but still notes the taint: the lattice assumption, not the key family
    let th = Table::with_bytes(1 << 20);
    let r = th.load_proofs_with(&p, LoadOpts { hints_only: true, ..LoadOpts::default() }).unwrap();
    assert_eq!((r.mode, r.stored), (Some(0x0031), 4));
    assert_eq!(th.taint(), 0x0010);
    // a key family without the lattice assumption is no tag this engine writes: refused
    retag(&p, 0x0021);
    assert!(load(&Table::with_bytes(1 << 20), &p).unwrap_err().to_string().contains("header this prover does not know"));
    // format 2 and format 1 files are untagged: they taint as untagged inputs (no gate: no deny)
    let f2 = tmp("f2.bin");
    std::fs::write(&f2, [b"PNPROOF\x02".as_slice(), &records10(true)].concat()).unwrap();
    let t = Table::with_bytes(1 << 20);
    let r = t.load_proofs_with(&f2, LoadOpts { assume_epoch: Some(PROOF_EPOCH), ..LoadOpts::default() }).unwrap();
    assert_eq!((r.format, r.mode, r.stored, r.admit.bits), (2, None, 1, UNTAGGED_INPUT));
    assert_eq!(t.save_mode(), 0x0101);
    let f1 = tmp("f1.bin");
    std::fs::write(&f1, records10(false)).unwrap();
    let t = Table::with_bytes(1 << 20);
    assert_eq!(t.load_proofs_legacy(&f1, 1).unwrap(), 1);
    assert_eq!(t.save_mode(), 0x0101);
    for f in [&p, &p3, &p4, &q, &f1, &f2] {
        let _ = std::fs::remove_file(f);
    }
}

/// proofs-diff: an untagged input's header is kept byte for byte; a tagged input's tag gets its tagged bases'
/// assumption bits (not their key family); key-family mismatches, non-strict bases of strict inputs and unknown
/// tags are refused.
#[test]
fn proofs_diff_tags() {
    let inp = save(&table_n(0, 2000, 10), "d-in.bin");
    let base = save(&table_n(0, 1000, 10), "d-base.bin");
    let out = tmp("d-out.bin");
    let diff = |i: &str, b: &[&str]| proofs_diff(i, &b.iter().map(|s| s.to_string()).collect::<Vec<_>>(), &out);
    // both strict: strict diff
    let d = diff(&inp, &[&base]).unwrap();
    assert_eq!((d.kept, d.dropped, d.mode), (1000, 1000, 0x0001));
    assert_eq!(tag_of(&out), 0x0001);
    // untagged input: the header byte for byte, whatever the bases
    retag(&inp, 0);
    retag(&base, 0x0013);
    let d = diff(&inp, &[&base]).unwrap();
    assert_eq!(d.mode, 0);
    assert_eq!(std::fs::read(&out).unwrap()[..16], std::fs::read(&inp).unwrap()[..16]);
    // a non-strict input: the bases' assumption bits join its tag; the diff with its bases holds every record
    retag(&inp, 0x0013);
    retag(&base, 0x0041);
    let d = diff(&inp, &[&base]).unwrap();
    assert_eq!((d.kept, d.mode), (1000, 0x0053));
    assert_eq!(tag_of(&out), 0x0053);
    let out2 = tmp("d-out2.bin");
    let out_copy = tmp("d-outc.bin");
    std::fs::copy(&out, &out_copy).unwrap();
    let d = proofs_diff(&inp, &[base.clone(), out_copy.clone()], &out2).unwrap();
    assert_eq!((d.kept, d.dropped), (0, 2000), "the diff plus its base hold every record of the input");
    // an untagged base adds nothing
    retag(&base, 0);
    assert_eq!(diff(&inp, &[&base]).unwrap().mode, 0x0013);
    // refused: a strict input with a non-strict base; another key family; a tag this build does not know
    retag(&inp, 0x0001);
    retag(&base, 0x0013);
    let e = diff(&inp, &[&base]).unwrap_err().to_string();
    assert!(e.contains("tagged strict"), "{e}");
    retag(&inp, 0x0013);
    retag(&base, 0x0033);
    let e = diff(&inp, &[&base]).unwrap_err().to_string();
    assert!(e.contains("another family"), "{e}");
    retag(&base, 0x0401);
    let e = diff(&inp, &[&base]).unwrap_err().to_string();
    assert!(e.contains("does not know"), "{e}");
    for f in [&inp, &base, &out, &out2, &out_copy] {
        let _ = std::fs::remove_file(f);
    }
}

/// Tree files: a `mode` line (one, a known tag), an optional `uncertified` line; a legacy file reads as untagged.
#[test]
fn tree_text_mode_lines() {
    let t = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap();
    assert_eq!((t.mode, t.file_mode), (0x0001, None));
    let text = t.to_text();
    assert!(text.contains("\nmode 0x0001 strict\n"), "{text}");
    let t2 = Tree::from_text(&text, t.o.clone()).unwrap();
    assert_eq!((t2.file_mode, t2.mode), (Some(1), 1));
    assert_eq!(t2.to_text(), text);
    // a file written before mode tags: untagged, and saved tainted until a resume decides otherwise
    let old = text.replace("mode 0x0001 strict\n", "");
    let t3 = Tree::from_text(&old, t.o.clone()).unwrap();
    assert_eq!((t3.file_mode, t3.mode), (None, 0x0101));
    let t4 = Tree::from_text(&text.replace("mode 0x0001 strict", "mode 0x0013 near,lattice"), t.o.clone()).unwrap();
    assert_eq!((t4.file_mode, t4.mode), (Some(0x0013), 0x0013));
    for bad in ["mode 0x0401", "mode 0x0002", "mode 0x0000 untagged", "mode strict", "mode 0x0001 strict\nmode 0x0013 near,lattice"] {
        let r = Tree::from_text(&text.replace("mode 0x0001 strict", bad), t.o.clone());
        assert!(r.is_err(), "{bad}: loaded");
    }
    // the uncertified modes a tree rests on
    let mut t5 = Tree::new(&[CENTER], false, 1, TreeOpts::default()).unwrap();
    t5.uncertified = PROOFS_GOMOKU;
    let text5 = t5.to_text();
    assert!(text5.contains("\nuncertified 8 Gomoku mode, --gomoku\n"), "{text5}");
    let t6 = Tree::from_text(&text5, t5.o.clone()).unwrap();
    assert_eq!(t6.uncertified, PROOFS_GOMOKU);
    assert_eq!(t6.to_text(), text5);
    for bad in ["uncertified 64", "uncertified 0", "uncertified x", "uncertified 8\nuncertified 8"] {
        assert!(Tree::from_text(&text5.replace("uncertified 8 Gomoku mode, --gomoku", bad), t5.o.clone()).is_err(), "{bad}: loaded");
    }
}

/// The .meta sidecar's third line is the mode; the check reads line 1 only (two-line legacy files still pass).
#[test]
fn meta_mode_line() {
    let tt = table_of(&[(0, 10), (1, 11)]);
    let p = tmp("m.bin");
    save_tree_proofs(&tt, &p, false, 1).unwrap();
    let m = std::fs::read_to_string(format!("{p}.meta")).unwrap();
    let lines: Vec<&str> = m.lines().collect();
    assert_eq!(lines.len(), 3, "{m}");
    assert_eq!((lines[1], lines[2]), ("proofs 2", "mode 0x0001 strict"));
    check_proofs_meta(&p, false, 1).unwrap();
    std::fs::write(format!("{p}.meta"), format!("{}\n{}\n", lines[0], lines[1])).unwrap();
    check_proofs_meta(&p, false, 1).unwrap();
    let _ = std::fs::remove_file(&p);
    let _ = std::fs::remove_file(format!("{p}.meta"));
}

/// Each option's bit; nonzero exactly when the options are active; the tuning flags alone add nothing.
#[test]
fn mode_of_options() {
    let d = IbOpts::default();
    assert_eq!(mode_of(&d), 0);
    assert_eq!(mode_of(&IbOpts { near: 2, ..d }), NEAR | NEAR_ALL);
    assert_eq!(mode_of(&IbOpts { near: 2, near_quiet: true, ..d }), NEAR);
    assert_eq!(mode_of(&IbOpts { near: 3, near_quiet: true, near_last: 6, ..d }), NEAR | NEAR_LAST);
    assert_eq!(mode_of(&IbOpts { lattice: true, ..d }), LATTICE | LATTICE_KEYS);
    assert_eq!(mode_of(&IbOpts { lattice: true, merge_only: true, ..d }), LATTICE);
    assert_eq!(mode_of(&IbOpts { box_w: 7, ..d }), BOX);
    assert_eq!(mode_of(&IbOpts { near_p1: 2, ..d }), NEAR_P1);
    for o in [
        IbOpts { near_last: 6, ..d },
        IbOpts { near_quiet: true, ..d },
        IbOpts { near_seed: true, near_seed_full: true, ..d },
        IbOpts { keep_counters: true, ..d },
        IbOpts { lattice_plies: 3, rep_centre: true, census: true, ..d },
        IbOpts { profile: true, box_p2: true, merge_only: true, ..d },
    ] {
        assert_eq!(mode_of(&o), 0, "{o:?}");
        assert!(!o.active());
    }
    for near in [0, 2] {
        for lattice in [false, true] {
            for merge_only in [false, true] {
                for box_w in [0, 7] {
                    for near_p1 in [0, 2] {
                        for near_quiet in [false, true] {
                            for near_last in [0, 6] {
                                let o = IbOpts { near, lattice, merge_only, box_w, near_p1, near_quiet, near_last, ..d };
                                assert_eq!(mode_of(&o) != 0, o.active(), "{o:?}");
                                assert_eq!(mode_of(&o) & !KNOWN, 0);
                                assert!(tag_known(TAGGED | mode_of(&o)));
                            }
                        }
                    }
                }
            }
        }
    }
}

/// `IB_FLAGS` (what verify refuses) is exactly the set of options `IbOpts::from_args` reads, and each one changes
/// the options.
#[test]
fn ib_flags_match_ib_rs() {
    let src = include_str!("../src/ib.rs");
    let i = src.find("pub fn from_args").expect("ib.rs has from_args");
    let body = &src[i..];
    let body = &body[..body.find("\n    }\n").expect("end of from_args")];
    let mut found = std::collections::BTreeSet::new();
    let mut rest = body;
    while let Some(k) = rest.find("\"--") {
        let r = &rest[k + 1..];
        let e = r.find('"').unwrap();
        found.insert(r[..e].to_string());
        rest = &r[e + 1..];
    }
    let want: std::collections::BTreeSet<String> = IB_FLAGS.iter().map(|s| s.to_string()).collect();
    assert_eq!(found, want, "hygiene::IB_FLAGS is out of sync with IbOpts::from_args");
    for f in IB_FLAGS {
        let a: Vec<String> = ["pente", "x", f, "2"].iter().map(|s| s.to_string()).collect();
        assert_ne!(IbOpts::from_args(&a), IbOpts::default(), "{f} changes nothing");
    }
}
