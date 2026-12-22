//! Corrupted certificates must be rejected: one change each (a flipped winning move, a flipped plain Player 1 move
//! whose child is then read at another position, a Player 1 item at a Player 2 node, a dropped reply, a false win
//! claim, a bad default, a bad REF, an extra DEF, a shortened run, a changed root move or anchor stone, wrong END
//! count, trailing bytes, truncations), the targeted kinds for the reason they target, and random byte flips must
//! never panic (accepted flips are counted inside and outside META).
mod common;
use certcheck::check::Why;
use certcheck::corrupt::{KINDS, corrupt};
use common::*;

/// The targeted corruptions must be rejected for their own reason: bad-def by the default's test (DefaultNotWin,
/// nothing else can fire), p1-at-p2 by the side test (WrongSide), flip-p1 inside the kept child (the flipped item
/// itself is legal and quiet), at a body offset in the child's bytes.
pub fn assert_targeted(name: &str, orig: &[u8], kind: &str, bad: &[u8]) {
    let r = check_bytes(bad).expect_err("rejected");
    match kind {
        "bad-def" => assert_eq!(r.why, Why::DefaultNotWin, "{name}: bad-def rejected for {:?}", r.why),
        "p1-at-p2" => assert_eq!(r.why, Why::WrongSide, "{name}: p1-at-p2 rejected for {:?}", r.why),
        "flip-p1" => {
            let c = certcheck::ast::parse(orig).unwrap();
            let path = certcheck::corrupt::first_p1(&c).unwrap();
            let at = certcheck::ast::offset_of(&c, &path).unwrap();
            let len = certcheck::ast::item_len(certcheck::ast::get_mut(&mut c.clone(), &path).unwrap());
            assert_eq!(r.record, Some(path.record as u64), "{name}: flip-p1 rejected in another record ({:?})", r.why);
            let o = r.offset as usize;
            assert!(o >= at + 2 && o < at + len, "{name}: flip-p1 rejected at body offset {o} ({:?}), not inside the child [{}, {})", r.why, at + 2, at + len);
        }
        _ => {}
    }
}

#[test]
fn every_corruption_of_every_true_golden_is_rejected() {
    let mut applied = std::collections::BTreeMap::new();
    for g in true_goldens() {
        if g.expect != "ACCEPTED" && g.expect != "CONDITIONAL" {
            continue;
        }
        for &k in KINDS.iter() {
            let Ok(bad) = corrupt(&g.bytes, k, None) else { continue };
            if bad == g.bytes {
                continue;
            }
            let v = verdict(&bad);
            assert!(v.starts_with("REJECTED"), "{} corrupted by {k} was {v}", g.name);
            assert_targeted(g.name, &g.bytes, k, &bad);
            *applied.entry(k).or_insert(0) += 1;
        }
    }
    println!("{applied:?}");
    for k in KINDS {
        assert!(applied.get(k).copied().unwrap_or(0) > 0, "corruption {k} applied to no golden");
    }
}

#[test]
fn truncations_are_rejected() {
    for g in true_goldens() {
        let n = g.bytes.len();
        for i in 0..10 {
            let at = n * i / 10;
            let v = verdict(&g.bytes[..at]);
            assert!(v.starts_with("REJECTED"), "{} cut at {at}: {v}", g.name);
        }
        assert!(verdict(&g.bytes[..n - 1]).starts_with("REJECTED"));
    }
}

#[test]
fn random_byte_flips_never_panic() {
    // 3000 single-bit flips over all goldens: no panic; an accepted flip is either inside the META record (skipped
    // by the checker) or a byte change that keeps a valid proof (for example a run end that still covers the same
    // empty cells); the outside-META ones are listed. The engine's independent re-checker repeats random flips on
    // emitter output (native/tests/cert/e2e.rs) and must agree on every verdict.
    let mut x: u64 = 0x2545_F491_4F6C_DD1D;
    let (mut in_meta, mut outside) = (0, Vec::new());
    let gs: Vec<Golden> = true_goldens().into_iter().chain(false_goldens()).collect();
    for i in 0..3000 {
        let g = &gs[i % gs.len()];
        let mut b = g.bytes.clone();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let at = (x as usize) % b.len();
        b[at] ^= 1 << ((x >> 32) % 8);
        if check_bytes(&b).is_ok() {
            let spans = certcheck::ast::record_spans(&g.bytes).unwrap();
            if spans.iter().any(|&(t, s0, e)| t == certcheck::check::REC_META && at >= s0 + 5 && at < e) {
                in_meta += 1;
            } else {
                outside.push(format!("{} byte {at}", g.name));
            }
        }
    }
    println!("{} of 3000 flipped certificates accepted: {in_meta} inside META, {} outside: {outside:?}", in_meta + outside.len(), outside.len());
}
