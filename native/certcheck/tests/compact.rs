//! Compaction (untrusted, `certcheck compact`): unreachable anchors are dropped, REFs renumbered, and the result is
//! accepted exactly when the input is; a certificate with nothing to drop comes back byte for byte.
mod common;
use certcheck::compact::{plan, rewrite};
use certcheck::rules::*;
use certcheck::write;
use common::*;

fn compact(b: &[u8]) -> (Vec<u8>, certcheck::compact::CompactReport) {
    let p = plan(b).expect("plan");
    let mut out = Vec::new();
    let r = rewrite(b, &mut out, &p).expect("rewrite");
    assert_eq!(r.anchors_out, p.report.anchors_out);
    assert_eq!(r.bytes_in as usize, b.len());
    assert_eq!(r.bytes_out as usize, out.len());
    (out, r)
}

#[test]
fn goldens_with_nothing_to_drop_come_back_unchanged() {
    for g in true_goldens().into_iter().chain(false_goldens()) {
        let Ok(p) = plan(&g.bytes[..]) else { continue };
        if p.report.dropped() > 0 {
            continue;
        }
        let (out, _) = compact(&g.bytes);
        assert_eq!(out, g.bytes, "{}: compaction with nothing to drop changed the bytes", g.name);
    }
}

#[test]
fn unreachable_anchors_are_dropped_and_refs_renumbered() {
    // g13 with two garbage segments in front: anchor 0 (the block position, P1WIN K7) and anchor 1 (the same
    // position, REF to anchor 0: referenced, but no chain from the root reaches it); the real block is anchor 2 and
    // the root refers to it. Compaction must drop 0 and 1, renumber the root's REF 2 -> 0, and give g13 exactly.
    let r13 = mv("K10 K3 K9 K16 K8 G3 K11");
    let p13 = root(&r13);
    let a13 = play(&p13, cell("K12"));
    let win = |m: u16| {
        let mut b = Vec::new();
        write::push_p1win(&mut b, m);
        b
    };
    let rf = |t: u32| {
        let mut b = Vec::new();
        write::push_ref(&mut b, 0, t);
        b
    };
    let padded = write::cert_bytes(&r13, &[(a13.clone(), win(cell("K7"))), (a13.clone(), rf(0)), (a13.clone(), win(cell("K7"))), (p13.clone(), p2d_with(&p13, cell("K12"), &[(cell("K12"), rf(2))]))]);
    assert_eq!(verdict(&padded), "ACCEPTED");
    let (out, r) = compact(&padded);
    assert_eq!((r.anchors_in, r.anchors_out), (4, 2));
    let g13 = true_goldens().into_iter().find(|g| g.name == "g13-two-segments").unwrap();
    assert_eq!(out, g13.bytes, "compacted padded g13 is g13");
    assert_eq!(verdict(&out), "ACCEPTED");
    // the census sees no unreferenced anchor afterwards
    let c = certcheck::census::census_file(&out[..]).unwrap();
    assert_eq!(c.unreferenced(), (0, 0));
}

#[test]
fn rejected_certificates_stay_rejected() {
    // compaction keeps holes and everything the root reaches: a false golden it can rewrite without dropping an
    // anchor is still rejected. Compaction is not a checker: f38's only fault is an unreachable segment, which it
    // drops, leaving g01's valid proof of f38's root (accepted).
    let mut n = 0;
    for g in false_goldens() {
        let Ok(p) = plan(&g.bytes[..]) else { continue };
        let mut out = Vec::new();
        if rewrite(&g.bytes[..], &mut out, &p).is_err() {
            continue;
        }
        let v = verdict(&out);
        if g.name == "f38-no-replies" {
            assert_eq!((p.report.dropped(), v.as_str()), (1, "ACCEPTED"), "f38 compacted");
            continue;
        }
        assert_eq!(p.report.dropped(), 0, "{}: an unexpected unreachable anchor", g.name);
        assert!(v.starts_with("REJECTED"), "{}: compacted to {v}", g.name);
        n += 1;
    }
    assert!(n >= 20, "{n} false goldens compacted");
    let hole = true_goldens().into_iter().find(|g| g.name == "g10-hole").unwrap();
    let (out, _) = compact(&hole.bytes);
    assert_eq!(verdict(&out), "REJECTED:Hole");
}
