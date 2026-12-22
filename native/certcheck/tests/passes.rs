//! Rules 2 (Player 2 may pass, docs/lab/rules-signoff.md): what each kind of Player 2 node owes the pass, and that the
//! same bytes keep their old meaning under rules 1.
mod common;
use certcheck::check::{RULES, RULES_PASS};
use certcheck::rules::*;
use certcheck::write;
use common::*;

fn win(s: &str) -> Vec<u8> {
    let mut b = Vec::new();
    write::push_p1win(&mut b, cell(s));
    b
}
fn rf(t: u32) -> Vec<u8> {
    let mut b = Vec::new();
    write::push_ref(&mut b, 0, t);
    b
}
/// White has an open four K8-K11, Black to move: K12 and K7 both win.
fn open_four() -> (Vec<u16>, Pos) {
    let m = mv("K10 A1 K9 D1 K8 G1 K11");
    let p = root(&m);
    (m, p)
}
/// Every reply answered explicitly, then `tail` (the pass slot or nothing).
fn all_explicit(p: &Pos, tail: &[u8]) -> Vec<u8> {
    let (a, b) = (win("K12"), win("K7"));
    let mut v = Vec::new();
    write::push_p2(&mut v);
    write::push_slots(&mut v, p, |r| write::Slot::Item(if r == cell("K12") { &b } else { &a }));
    v.extend_from_slice(tail);
    v
}
/// A template that fits only the reply A19 (a REF to the position after it); the rest explicit. It fails on a pass.
fn template_without_pass() -> Vec<u8> {
    let (m, p) = open_four();
    let a = play(&p, cell("A19"));
    let (x, y) = (win("K12"), win("K7"));
    let mut v = Vec::new();
    write::push_p2t(&mut v, &rf(0));
    write::push_slots(&mut v, &p, |r| if r == cell("A19") { write::Slot::Def } else { write::Slot::Item(if r == cell("K12") { &y } else { &x }) });
    write::cert_bytes_rules(&m, &[(a, win("K12")), (p, v)], RULES_PASS)
}

#[test]
fn a_pass_changes_only_the_turn() {
    let (_, p) = open_four();
    let q = pass(&p);
    assert_eq!((q.to_move, q.cap1, q.cap2), (1, p.cap1, p.cap2));
    assert!(q.cells == p.cells && pass(&q) == p);
}

#[test]
fn a_winning_default_answers_the_pass() {
    let (m, p) = open_four();
    let b = p2d_with(&p, cell("K12"), &[(cell("K12"), win("K7"))]);
    for rules in [RULES, RULES_PASS] {
        assert_eq!(verdict(&write::cert_bytes_rules(&m, &[(p.clone(), b.clone())], rules)), "ACCEPTED");
    }
}

#[test]
fn a_node_without_a_default_owes_a_pass_item() {
    let (m, p) = open_four();
    let c = |tail: &[u8], rules| verdict(&write::cert_bytes_rules(&m, &[(p.clone(), all_explicit(&p, tail))], rules));
    assert_eq!(c(&[], RULES), "ACCEPTED");
    assert_eq!(c(&[], RULES_PASS), "REJECTED:Truncated");
    assert_eq!(c(&win("K12"), RULES_PASS), "ACCEPTED");
    assert_eq!(c(&win("K12"), RULES), "REJECTED:BodyLength");
    assert_eq!(c(&win("A10"), RULES_PASS), "REJECTED:NotWon");
}

#[test]
fn a_template_must_answer_the_pass() {
    assert_eq!(verdict(&template_without_pass()), "REJECTED:RefMismatch");
    let mut old = template_without_pass();
    old[10] = 1; // the same bytes under rules 1
    assert_eq!(verdict(&old), "ACCEPTED");
}

#[test]
fn unknown_rules_are_refused() {
    let (m, p) = open_four();
    for rules in [0, 3, 0x0102] {
        assert_eq!(verdict(&write::cert_bytes_rules(&m, &[(p.clone(), all_explicit(&p, &win("K12")))], rules)), "REJECTED:BadRules");
    }
}

#[test]
fn the_tools_keep_the_pass_item() {
    let (m, p) = open_four();
    // anchor 0 is unreferenced; anchor 1 (the position after the pass) is used only by the pass item
    let junk = play(&p, cell("A19"));
    let b = write::cert_bytes_rules(&m, &[(junk, win("K12")), (pass(&p), win("K12")), (p.clone(), all_explicit(&p, &rf(1)))], RULES_PASS);
    assert_eq!(verdict(&b), "ACCEPTED");
    let c = certcheck::ast::parse(&b).unwrap();
    assert_eq!(certcheck::ast::encode(&c), b);
    let mut refs = 0;
    certcheck::ast::walk(&c, &mut |it, q, path| {
        if matches!(it, certcheck::ast::Item::Ref { .. }) {
            refs += 1;
            assert_eq!(certcheck::ast::pos_at(&c, path).as_ref(), Some(q));
            assert_eq!(*q, pass(&p));
        }
    });
    assert_eq!(refs, 1);
    let plan = certcheck::compact::plan(&b[..]).unwrap();
    assert_eq!(plan.keep, [false, true, true]);
    let mut out = Vec::new();
    certcheck::compact::rewrite(&b[..], &mut out, &plan).unwrap();
    assert_eq!(verdict(&out), "ACCEPTED");
    let s = certcheck::census::census_file(&b[..]).unwrap();
    assert!(s.errors.is_empty(), "{:?}", s.errors);
    assert_eq!(s.passes, [0, 0, 1]);
}

/// The dangerous mutants: a checker that forgets the pass must be caught by the certificates above.
#[cfg(feature = "mutants")]
#[test]
fn a_checker_that_forgets_the_pass_is_caught() {
    use std::sync::atomic::Ordering::Relaxed;
    let (m, p) = open_four();
    let none = write::cert_bytes_rules(&m, &[(p.clone(), all_explicit(&p, &[]))], RULES_PASS);
    certcheck::MUTANT.store(40, Relaxed);
    let a = verdict(&none);
    certcheck::MUTANT.store(41, Relaxed);
    let b = verdict(&template_without_pass());
    certcheck::MUTANT.store(0, Relaxed);
    assert_eq!((a.as_str(), b.as_str()), ("ACCEPTED", "ACCEPTED"));
}
