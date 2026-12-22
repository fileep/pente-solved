//! Test-only certificate builder (untrusted, like the emitter): root sequences with captures, a tiny
//! continuous-four builder on the checker's own rules, slot encoding with defaults and templates, and the golden
//! set (true goldens the checker must accept, false goldens it must reject, each with its expected verdict).
//! The goldens are cross-checked by the engine's independent re-checker (native/tests/cert/recheck.rs).
#![allow(dead_code)]
use certcheck::check::{self, Accepted, Reject, Why};
use certcheck::rules::*;
use certcheck::sym::sym_cell;
use certcheck::write::{self, Slot};

pub fn mv(s: &str) -> Vec<u16> {
    parse_moves(s).unwrap_or_else(|| panic!("bad moves {s}"))
}

pub fn cell(s: &str) -> u16 {
    parse_cell(s).unwrap_or_else(|| panic!("bad cell {s}"))
}

pub fn xy(x: u16, y: u16) -> u16 {
    19 * y + x
}

pub fn root(moves: &[u16]) -> Pos {
    play_root(moves).unwrap_or_else(|e| panic!("bad root {:?}: {e:?}", moves.iter().map(|&m| cell_name(m)).collect::<Vec<_>>()))
}

pub fn check_bytes(b: &[u8]) -> Result<Accepted, Reject> {
    check::check_file(b)
}

/// "ACCEPTED", "CONDITIONAL" or "REJECTED:<Why>".
pub fn verdict(b: &[u8]) -> String {
    match check_bytes(b) {
        Ok(a) if a.assumptions.is_empty() => "ACCEPTED".into(),
        Ok(_) => "CONDITIONAL".into(),
        Err(r) => format!("REJECTED:{}", why_name(r.why)),
    }
}

/// The reason's name without its data ("P2Wins" for P2Wins(42)).
pub fn why_name(w: Why) -> String {
    let s = format!("{w:?}");
    s.split('(').next().unwrap().to_string()
}

/// Root move list from wanted (player, cell) moves in order: whenever the next wanted move belongs to the player
/// not on move, a filler of the player on move is inserted (Player 1 fillers on row 1 at even columns, Player 2
/// fillers on row 3 at odd columns: no two fillers touch, so they make no pair, line or capture).
pub fn sequence(wants: &[(u8, u16)]) -> Vec<u16> {
    let mut out = Vec::new();
    let mut to_move = 1u8;
    let (mut f1, mut f2) = (0u16, 0u16);
    for &(p, c) in wants {
        while p != to_move {
            let f = if to_move == 1 {
                f1 += 1;
                xy(2 * (f1 - 1), 18)
            } else {
                f2 += 1;
                xy(2 * (f2 - 1) + 1, 16)
            };
            out.push(f);
            to_move = other(to_move);
        }
        out.push(c);
        to_move = other(to_move);
    }
    out
}

/// Wanted moves giving Player 1 `k1` captured pairs (top-left, rows 19, 17, ...) and Player 2 `k2` (top-right),
/// starting with K10.
pub fn capture_wants(k1: u16, k2: u16) -> Vec<(u8, u16)> {
    let mut w = vec![(1, CENTER)];
    for k in 0..k1 {
        let y = 2 * k;
        w.extend([(2, xy(1, y)), (1, xy(0, y)), (2, xy(2, y)), (1, xy(3, y))]);
    }
    for k in 0..k2 {
        let y = 2 * k;
        w.extend([(2, xy(18, y)), (1, xy(17, y)), (2, xy(14, y + 1)), (1, xy(16, y)), (2, xy(15, y))]);
    }
    w
}

/// The cells where Player 1 wins at once (Player 1 to move or not: `wins_at` reads the board).
pub fn p1_wins(pos: &Pos) -> Vec<u16> {
    (0..NCELLS as u16).filter(|&c| pos.cells[c as usize] == EMPTY && wins_at(pos, 1, c)).collect()
}

fn near_stone(pos: &Pos, c: u16, r: i32) -> bool {
    let (x, y) = ((c % 19) as i32, (c / 19) as i32);
    for dy in -r..=r {
        for dx in -r..=r {
            let (a, b) = (x + dx, y + dy);
            if (0..19).contains(&a) && (0..19).contains(&b) && pos.cells[(19 * b + a) as usize] != EMPTY {
                return true;
            }
        }
    }
    false
}

/// A Player 1 item at `pos` (Player 1 to move) by continuous threats on the checker's rules: an immediate win,
/// else a move after which Player 1 threatens to win at once and Player 2 cannot win at once, whose Player 2 node
/// `p2_item` refutes; `depth` Player 1 moves at most.
pub fn p1_item(pos: &Pos, depth: u32, templates: bool) -> Option<Vec<u8>> {
    if let Some(&w) = p1_wins(pos).first() {
        let mut b = Vec::new();
        write::push_p1win(&mut b, w);
        return Some(b);
    }
    if depth == 0 {
        return None;
    }
    for m in 0..NCELLS as u16 {
        if !legal(pos, m) || !near_stone(pos, m, 2) {
            continue;
        }
        let q = play(pos, m);
        if p1_wins(&q).is_empty() || (0..NCELLS as u16).any(|r| q.cells[r as usize] == EMPTY && wins_at(&q, 2, r)) {
            continue;
        }
        if let Some(child) = p2_item(&q, depth - 1, templates) {
            let mut b = Vec::new();
            write::push_p1(&mut b, m);
            b.extend(child);
            return Some(b);
        }
    }
    None
}

/// A Player 2 item at `q` (Player 2 to move, no immediate win for Player 2): a P2D on one of Player 1's winning
/// cells, explicit items for that cell and Player 2's capturing replies; with `templates` and no winning cell, a
/// P2T whose template is Player 1's line after a Player 2 pass.
pub fn p2_item(q: &Pos, depth: u32, templates: bool) -> Option<Vec<u8>> {
    let empties: Vec<u16> = (0..NCELLS as u16).filter(|&r| q.cells[r as usize] == EMPTY).collect();
    if empties.iter().any(|&r| wins_at(q, 2, r)) {
        return None;
    }
    let explicit_for = |r: u16| -> Option<Vec<u8>> {
        let q2 = play(q, r);
        p1_item(&q2, depth, templates)
    };
    for d in p1_wins(q) {
        let mut items: Vec<(u16, Vec<u8>)> = Vec::new();
        let mut ok = true;
        for &r in &empties {
            if r == d || count_caps(q, r, 2) != 0 {
                match explicit_for(r) {
                    Some(b) => items.push((r, b)),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if ok {
            let mut b = Vec::new();
            write::push_p2d(&mut b, d);
            write::push_slots(&mut b, q, |r| match items.iter().find(|(c, _)| *c == r) {
                Some((_, x)) => Slot::Item(x),
                None => Slot::Def,
            });
            return Some(b);
        }
    }
    if templates && depth > 0 {
        let mut flip = q.clone();
        flip.to_move = 1;
        let t = p1_item(&flip, depth, false)?;
        let mut items: Vec<(u16, Vec<u8>)> = Vec::new();
        for &r in &empties {
            let q2 = play(q, r);
            let fits = check::check_item(false, &[], &t, 0, &q2, 0) == Ok(t.len());
            if !fits {
                items.push((r, explicit_for(r)?));
            }
        }
        let mut b = Vec::new();
        write::push_p2t(&mut b, &t);
        write::push_slots(&mut b, q, |r| match items.iter().find(|(c, _)| *c == r) {
            Some((_, x)) => Slot::Item(x),
            None => Slot::Def,
        });
        return Some(b);
    }
    None
}

/// The item proving P1Wins at `pos` (either side to move).
pub fn auto_item(pos: &Pos, depth: u32, templates: bool) -> Option<Vec<u8>> {
    if pos.to_move == 1 { p1_item(pos, depth, templates) } else { p2_item(pos, depth, templates) }
}

/// A one-segment certificate for `moves` (the root's own item built by `auto_item`).
pub fn auto_cert(moves: &[u16], depth: u32, templates: bool) -> Vec<u8> {
    let p = root(moves);
    let body = auto_item(&p, depth, templates).unwrap_or_else(|| panic!("no certificate for {:?}", moves.iter().map(|&m| cell_name(m)).collect::<Vec<_>>()));
    write::cert_bytes(moves, &[(p, body)])
}

fn p1win(m: u16) -> Vec<u8> {
    let mut b = Vec::new();
    write::push_p1win(&mut b, m);
    b
}

/// A P2D node at `q` on d with explicit items for the listed replies and DEF everywhere else.
pub fn p2d_with(q: &Pos, d: u16, items: &[(u16, Vec<u8>)]) -> Vec<u8> {
    let mut b = Vec::new();
    write::push_p2d(&mut b, d);
    write::push_slots(&mut b, q, |r| match items.iter().find(|(c, _)| *c == r) {
        Some((_, x)) => Slot::Item(x),
        None => Slot::Def,
    });
    b
}

/// A golden certificate: its name, bytes, and the verdict the real checker must give.
pub struct Golden {
    pub name: &'static str,
    pub bytes: Vec<u8>,
    pub expect: String,
    pub what: &'static str,
}

fn g(name: &'static str, what: &'static str, bytes: Vec<u8>, expect: &str) -> Golden {
    Golden { name, bytes, expect: expect.to_string(), what }
}

/// The true goldens (tests/golden/*.pcrt).
pub fn true_goldens() -> Vec<Golden> {
    let mut out = Vec::new();
    // g01: open four, P1WIN (the worked example of cert-format.md)
    let r01 = mv("K10 K3 K9 K16 K8 G3 K11 N3");
    out.push(g("g01-open-four", "Player 1 completes an open four (P1WIN K12)", write::cert_bytes(&r01, &[(root(&r01), p1win(cell("K12")))]), "ACCEPTED"));
    // g02: four-three: a closed four forces the block, then the three becomes an open four
    out.push(g("g02-four-three", "four-three: P1, P2D with an explicit block, DEFTO / DEFREST", auto_cert(&mv("K10 K7 K9 A1 K8 A3 L11 A5 M11 A7"), 3, false), "ACCEPTED"));
    // g03: Player 2 to move facing an open four
    out.push(g("g03-p2-open-four", "Player 2 to move facing an open four (P2D, one explicit reply)", auto_cert(&mv("K10 K3 K9 K16 K8 G3 K11"), 1, false), "ACCEPTED"));
    // g04: the 5th pair
    let mut w = capture_wants(4, 0);
    w.extend([(2, cell("L10")), (2, cell("M10"))]);
    let r04 = sequence(&w);
    out.push(g("g04-fifth-pair", "Player 1 takes the 5th pair (P1WIN N10)", write::cert_bytes(&r04, &[(root(&r04), p1win(cell("N10")))]), "ACCEPTED"));
    // g05: overline
    let r05 = mv("K10 A1 L7 A3 L8 A5 L9 A7 L11 A9 L12 A11");
    out.push(g("g05-overline", "Player 1 makes six in a row (P1WIN L10)", write::cert_bytes(&r05, &[(root(&r05), p1win(cell("L10")))]), "ACCEPTED"));
    // g06 / g07: diagonal and anti-diagonal fives
    let r06 = mv("K10 A1 L9 A3 M8 A5 N7 A7");
    out.push(g("g06-diagonal", "five on the diagonal (P1WIN O6)", write::cert_bytes(&r06, &[(root(&r06), p1win(cell("O6")))]), "ACCEPTED"));
    let r07 = mv("K10 A1 L11 A3 M12 A5 N13 A7");
    out.push(g("g07-antidiagonal", "five on the anti-diagonal (P1WIN O14)", write::cert_bytes(&r07, &[(root(&r07), p1win(cell("O14")))]), "ACCEPTED"));
    // g08: moving into a flanked gap is safe
    let r08 = mv("K10 A1 N8 A3 N9 A5 N11 M10 N12 P10 O10 A7");
    out.push(g("g08-safe-gap", "Player 1 completes five by moving into M10 _ O10 P10 (no passive capture)", write::cert_bytes(&r08, &[(root(&r08), p1win(cell("N10")))]), "ACCEPTED"));
    // g09: REF under a symmetry: the root is mirror-symmetric (s = 4), H5 and M5 share one anchor
    let r09 = mv("K10 K3 K9 K16 K8 G3 K18 N3 K11");
    let p09 = root(&r09);
    let a09 = play(&p09, cell("H5"));
    let mut ref0 = Vec::new();
    write::push_ref(&mut ref0, 0, 0);
    let mut ref4 = Vec::new();
    write::push_ref(&mut ref4, 4, 0);
    let body09 = p2d_with(&p09, cell("K12"), &[(cell("K12"), p1win(cell("K7"))), (cell("H5"), ref0), (cell("M5"), ref4)]);
    out.push(g("g09-ref-symmetry", "a REF with symmetry 4 (M5 maps to H5's anchor)", write::cert_bytes(&r09, &[(a09, p1win(cell("K12"))), (p09, body09)]), "ACCEPTED"));
    // g10: a hole
    let mut hole = Vec::new();
    write::push_hole(&mut hole);
    out.push(g("g10-hole", "one HOLE (emitter output): rejected", write::cert_bytes(&r01, &[(root(&r01), hole)]), "REJECTED:Hole"));
    // g11: a template: two open threes, Player 2 to move; most replies take the template (Player 1's line after a pass)
    out.push(g("g11-template", "P2T: Player 2 cannot stop two open threes", auto_cert(&mv("K10 A1 F9 T1 F10 A19 F11 T19 O9 A10 O10 T10 O11"), 2, true), "ACCEPTED"));
    // g12: an assumption: the root is proved given P1Wins after the block K12
    let r12 = mv("K10 K3 K9 K16 K8 G3 K11");
    let p12 = root(&r12);
    let a12 = play(&p12, cell("K12"));
    let mut w12 = write::Writer::new(Vec::new(), &r12).unwrap();
    w12.assume(&a12).unwrap();
    let mut refa = Vec::new();
    write::push_ref(&mut refa, 0, 0);
    w12.segment(&p12, &p2d_with(&p12, cell("K12"), &[(cell("K12"), refa)])).unwrap();
    out.push(g("g12-assume", "ASSUME: accepted given P1Wins after K12", w12.end().unwrap(), "CONDITIONAL"));
    // g13: DEFTO across occupied cells and a REF to an anchor that is not the root (two segments, s = 0)
    let r13 = mv("K10 K3 K9 K16 K8 G3 K11");
    let p13 = root(&r13);
    let a13 = play(&p13, cell("K12"));
    let mut ref13 = Vec::new();
    write::push_ref(&mut ref13, 0, 0);
    out.push(g("g13-two-segments", "the block K12 as its own anchor, referenced from the root", write::cert_bytes(&r13, &[(a13, p1win(cell("K7"))), (p13.clone(), p2d_with(&p13, cell("K12"), &[(cell("K12"), ref13)]))]), "ACCEPTED"));
    // g14: REFs under the quarter turns s = 1 and s = 3 (the only symmetries that are not their own inverse, so the
    // only ones that tell the REF direction apart): a root invariant under s = 1, four replies in one orbit, one anchor
    out.push(g("g14-ref-quarter-turns", "REFs with s = 3, 2, 1 from the replies J12, M11, L8 to H9's anchor (a root invariant under the quarter turn)", quarter_turn_cert(false), "ACCEPTED"));
    out
}

fn ref_item(s: u8, t: u32) -> Vec<u8> {
    let mut b = Vec::new();
    write::push_ref(&mut b, s, t);
    b
}

/// The root of g14 / f39 (Player 2 to move, invariant under the quarter turn s = 1, (u, v) -> (-v, u) about K10):
/// Player 1 has K10 and four fours, the orbit of L14 M14 N14 O14 (winning cells K14 and P14 and their images);
/// Player 2 has four orbits of corner stones. No capture is possible. The root's P2D K14 answers K14 with P1WIN
/// P14 and the orbit of H9 explicitly: H9 by REF(0, anchor 0 = the position after H9, whose body is P1WIN K14), its
/// images under s = 1, 2, 3 (J12, M11, L8) by REF(3), REF(2), REF(1): the position after sym_cell(1, r) is
/// sym 1 of the anchor, and `same_under(d, s, a)` reads a.cells[sym_cell(s, c)] == d.cells[c], so s = 1^-1 = 3.
/// `swap` exchanges the quarter turns (f39: the inverse direction, rejected).
pub fn quarter_turn_cert(swap: bool) -> Vec<u8> {
    let uv = |u: i32, v: i32| (19 * (v + 9) + (u + 9)) as u16;
    let rot = |c: u16, k: usize| (0..k).fold(c, |x, _| sym_cell(1, x));
    let arm: Vec<u16> = (1..=4).map(|u| uv(u, -4)).collect();
    let seeds = [uv(-9, -9), uv(-9, -7), uv(-7, -9), uv(-7, -7)];
    let p1: Vec<u16> = (0..4).flat_map(|k| arm.iter().map(move |&a| (a, k))).map(|(a, k)| rot(a, k)).collect();
    let p2: Vec<u16> = (0..4).flat_map(|k| seeds.iter().map(move |&a| (a, k))).map(|(a, k)| rot(a, k)).collect();
    let mut moves = vec![CENTER];
    for i in 0..16 {
        moves.push(p2[i]);
        moves.push(p1[i]);
    }
    let p = root(&moves);
    assert_eq!(p.to_move, 2, "g14 root parity");
    for c in 0..NCELLS as u16 {
        assert_eq!(p.cells[rot(c, 1) as usize], p.cells[c as usize], "g14 root not invariant at {}", cell_name(c));
    }
    let (d, r) = (cell("K14"), cell("H9"));
    assert_eq!((d, cell("P14")), (uv(0, -4), uv(5, -4)));
    assert_eq!([rot(r, 1), rot(r, 2), rot(r, 3)], [cell("J12"), cell("M11"), cell("L8")]);
    let (s1, s3) = if swap { (1, 3) } else { (3, 1) };
    let items = vec![(d, p1win(cell("P14"))), (r, ref_item(0, 0)), (rot(r, 1), ref_item(s1, 0)), (rot(r, 2), ref_item(2, 0)), (rot(r, 3), ref_item(s3, 0))];
    write::cert_bytes(&moves, &[(play(&p, r), p1win(d)), (p.clone(), p2d_with(&p, d, &items))])
}

/// A Player 2-to-move root where Player 1 has the open four K8-K11 (winning cells K12 and K7) and `five` is Player
/// 2's only winning reply; the certificate answers `five` with P1WIN K12 as if it did not win.
fn p2_five_golden(name: &'static str, what: &'static str, moves: &str, five: &str) -> Golden {
    let r = mv(moves);
    let p = root(&r);
    assert_eq!(p.to_move, 2, "{name} root parity");
    let f = cell(five);
    let p2w: Vec<u16> = (0..NCELLS as u16).filter(|&c| p.cells[c as usize] == EMPTY && wins_at(&p, 2, c)).collect();
    assert_eq!(p2w, vec![f], "{name}: Player 2's winning replies");
    assert_eq!(p1_wins(&p), vec![cell("K12"), cell("K7")], "{name}: Player 1's winning cells");
    assert!((0..NCELLS as u16).all(|c| p.cells[c as usize] != EMPTY || count_caps(&p, c, 2) == 0), "{name}: no Player 2 capture");
    let d = cell("K12");
    g(name, what, write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, d, &[(d, p1win(cell("K7"))), (f, p1win(d))]))]), "REJECTED:P2Wins")
}

/// The false goldens (tests/golden/false/*.pcrt): each is accepted by one broken rule or check and rejected by
/// the real checker (tests/mutants.rs asserts the flip).
pub fn false_goldens() -> Vec<Golden> {
    let mut out = Vec::new();
    // f11: a DEF on a reply that captures (J10 takes K10+L10, breaking the four): mutants 11, 16, 23
    let r = mv("K10 M10 K9 A1 K8 A3 L10 A5 K11");
    let p = root(&r);
    out.push(g("f11-def-on-capture", "DEF on Player 2's capturing reply J10 (east)", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, cell("K12"), &[(cell("K12"), p1win(cell("K7")))]))]), "REJECTED:DefCaptures"));
    // f16: the default wins by the 5th pair (N10 takes L10 M10, flanked by K10); Player 2's K12 takes K11 K10, the
    // flank, so N10 no longer captures: a DEF there is false (mutants 11, 23)
    let mut w = capture_wants(4, 0);
    w.extend([(1, cell("K11")), (2, cell("L10")), (2, cell("M10")), (2, cell("K9")), (1, cell("E5")), (2, cell("F5")), (2, cell("G5"))]);
    let mut r = sequence(&w);
    if root(&r).to_move == 1 {
        r.push(xy(18, 10));
    }
    let p = root(&r);
    out.push(g("f16-def-breaks-flank", "DEF on K12, which captures the flank K10 of the default's capture N10", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, cell("N10"), &[(cell("N10"), p1win(cell("H5")))]))]), "REJECTED:DefCaptures"));
    // f12: Player 2 takes its 5th pair; the certificate answers as if it did not win: mutants 12, 29
    let mut w = capture_wants(0, 4);
    w.extend([(1, cell("K9")), (1, cell("K8")), (1, cell("K11")), (1, cell("D10")), (2, cell("C10")), (1, cell("E10"))]);
    let r = sequence(&w);
    let p = root(&r);
    assert_eq!(p.to_move, 2, "f12 root parity");
    let after = play(&p, cell("F10"));
    let w12 = p1_wins(&after);
    let d = cell("K12");
    out.push(g("f12-p2-fifth-pair", "Player 2's capture F10 is its 5th pair; the certificate plays on", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, d, &[(d, p1win(cell("K7"))), (cell("F10"), p1win(w12[0]))]))]), "REJECTED:P2Wins"));
    // f13: Player 2 completes five on the edge row; the certificate answers with a P1WIN: mutants 13, 29
    let r = mv("K10 B1 K9 C1 K8 D1 K11 E1 A1");
    let p = root(&r);
    let five = p2_five_cell(&p);
    out.push(g("f13-p2-five-edge", "Player 2 completes five on row 1; the certificate answers it", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, cell("K12"), &[(cell("K12"), p1win(cell("K7"))), (five, p1win(cell("K12")))]))]), "REJECTED:P2Wins"));
    // f06: Player 2 moves into a flanked gap with cap1 = 4; the certificate claims Player 1's 5th pair: mutant 6
    let mut w = capture_wants(4, 0);
    w.extend([(1, cell("K9")), (1, cell("K8")), (1, cell("K11")), (1, cell("D10")), (2, cell("F10")), (1, cell("G10"))]);
    let r = sequence(&w);
    let p = root(&r);
    assert_eq!(p.to_move, 2, "f06 root parity");
    out.push(g("f06-passive-capture", "Player 2's E10 into D10 _ F10 G10 is safe; the certificate claims the 5th pair", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, cell("K12"), &[(cell("K12"), p1win(cell("K7"))), (cell("E10"), p1win(cell("A10")))]))]), "REJECTED:NotWon"));
    // f14: a 1-stone "capture" for the 5th pair: mutant 14
    let mut w = capture_wants(4, 0);
    w.push((2, cell("L10")));
    let r = sequence(&w);
    let r = if root(&r).to_move == 1 { r } else { let mut x = r; x.push(xy(18, 10)); x };
    out.push(g("f14-fake-capture", "M10 encloses one stone (X O X): no capture", write::cert_bytes(&r, &[(root(&r), p1win(cell("M10")))]), "REJECTED:NotWon"));
    // f15: a "five" across the row boundary: mutant 15
    let r = mv("K10 A10 R5 A12 S5 A14 T5 A16 A4 C10");
    out.push(g("f15-row-wrap", "R5 S5 T5 | A4 B4 is no line", write::cert_bytes(&r, &[(root(&r), p1win(cell("B4")))]), "REJECTED:NotWon"));
    // f21 / f22: Player 2 wins at T1 (cell 360) / A19 (cell 0); slots written as if that cell were skipped
    for (name, what, r, skip) in [
        ("f21-cell-360", "Player 2 completes five at T1 (cell 360), which the slots skip", mv("K10 P1 K9 Q1 K8 R1 K11 S1 O1"), 360u16),
        ("f22-cell-0", "Player 2 completes five at A19 (cell 0), which the slots skip", mv("K10 B19 K9 C19 K8 D19 K11 E19 F19"), 0u16),
    ] {
        let p = root(&r);
        let mut q = p.clone();
        q.cells[skip as usize] = 2;
        let body = p2d_with(&q, cell("K12"), &[(cell("K12"), p1win(cell("K7")))]);
        out.push(g(name, what, write::cert_bytes(&r, &[(p, body)]), "REJECTED:P2Wins"));
    }
    // f24: DEF on the default cell itself (a closed four's only cell): mutant 24
    let r = mv("K10 K7 K9 A1 K8 A3 K11");
    let p = root(&r);
    let mut b = Vec::new();
    write::push_p2d(&mut b, cell("K12"));
    write::push_defrest(&mut b);
    out.push(g("f24-def-on-default", "DEFREST covers K12, the default cell itself", write::cert_bytes(&r, &[(p.clone(), b)]), "REJECTED:DefOnDefault"));
    // f25: a segment that refers to itself: mutant 25
    let r = mv("K10 K3");
    let mut b = Vec::new();
    write::push_ref(&mut b, 0, 0);
    out.push(g("f25-self-ref", "the root segment's body is REF(0, 0) to itself", write::cert_bytes(&r, &[(root(&r), b)]), "REJECTED:RefTarget"));
    // f26 / f27: an anchor equal in stones but not in captures / side to move: mutants 26, 27
    let r = mv("K10 K3 K9 K16 K8 G3 K11 N3");
    let p = root(&r);
    let mut a = p.clone();
    a.cap2 = 1;
    let mut b = Vec::new();
    write::push_ref(&mut b, 0, 0);
    out.push(g("f26-ref-caps", "REF to an anchor with cap2 = 1 (the root has 0)", write::cert_bytes(&r, &[(a, p1win(cell("K12"))), (p.clone(), b.clone())]), "REJECTED:RefMismatch"));
    let mut a = p.clone();
    a.to_move = 2;
    let ab = p2d_with(&a, cell("K12"), &[(cell("K12"), p1win(cell("K7")))]);
    out.push(g("f27-ref-to-move", "REF to an anchor with Player 2 to move (the root has Player 1)", write::cert_bytes(&r, &[(a, ab), (p.clone(), b)]), "REJECTED:RefMismatch"));
    // f28: the last segment proves another position: mutant 28
    out.push(g("f28-wrong-root", "the only segment proves g01's position; the header's root is K10 K3", write::cert_bytes(&mv("K10 K3"), &[(p.clone(), p1win(cell("K12")))]), "REJECTED:LastNotRoot"));
    // f30: a template that does not win: mutant 30
    let r = mv("K10 K3 K9 K16 K8 G3 K11");
    let p = root(&r);
    let mut b = Vec::new();
    write::push_p2t(&mut b, &p1win(cell("A10")));
    write::push_defrest(&mut b);
    out.push(g("f30-bad-template", "a P2T whose template (P1WIN A10) wins nowhere", write::cert_bytes(&r, &[(p, b)]), "REJECTED:NotWon"));
    // f31: a P1WIN that does not win: mutant 31
    let r = mv("K10 K3 K9 K16 K8 G3 K11 N3");
    out.push(g("f31-false-win", "P1WIN A10 (not a win)", write::cert_bytes(&r, &[(root(&r), p1win(cell("A10")))]), "REJECTED:NotWon"));
    // f33: a winning move on an occupied cell: mutant 33
    let r = mv("K10 L10 L8 A1 L9 A3 L11 A5 L12 A7");
    out.push(g("f33-occupied", "P1WIN L10, a cell Player 2 holds", write::cert_bytes(&r, &[(root(&r), p1win(cell("L10")))]), "REJECTED:Illegal"));
    // f34: the first stone off the centre: mutant 34
    let r = mv("K11 K4 K10 K17 K9 G4 K12 N4");
    let mut body = Vec::new();
    write::push_p1win(&mut body, cell("K13"));
    let mut fake = empty_pos();
    for (i, &m) in r.iter().enumerate() {
        fake.cells[m as usize] = if i % 2 == 0 { 1 } else { 2 };
    }
    out.push(g("f34-first-move", "the root starts at K11, not K10", write::cert_bytes(&r, &[(fake, body)]), "REJECTED:RootIllegal"));
    // f40: an assumption that is not smaller than the root (the root itself)
    let r = mv("K10 K3 K9 K16 K8 G3 K11");
    let p = root(&r);
    let mut w40 = write::Writer::new(Vec::new(), &r).unwrap();
    w40.assume(&p).unwrap();
    let mut b = Vec::new();
    write::push_ref(&mut b, 0, 0);
    w40.segment(&p, &b).unwrap();
    out.push(g("f40-assume-root", "ASSUME of the root itself (a cycle)", w40.end().unwrap(), "REJECTED:AssumeNotSmaller"));
    // f17-f20: Player 2's five on each axis other than f13's row, and its overline, answered as if it did not win
    // (mutants 17 and 8-10, the Player 2 halves of mutants 2-4)
    out.push(p2_five_golden("f17-p2-overline", "Player 2's F6 makes six in a row (C6-H6); the certificate answers it", "K10 C6 K9 D6 K8 E6 K11 G6 S19 H6 S17", "F6"));
    out.push(p2_five_golden("f18-p2-five-vertical", "Player 2 completes B2-B6 (B1 is Player 1's); the certificate answers B6", "K10 B2 K9 B3 K8 B4 K11 B5 B1", "B6"));
    out.push(p2_five_golden("f19-p2-five-diagonal", "Player 2 completes B6-F2 on the diagonal (A7 is Player 1's); the certificate answers F2", "K10 B6 K9 C5 K8 D4 K11 E3 A7", "F2"));
    out.push(p2_five_golden("f20-p2-five-antidiagonal", "Player 2 completes B2-F6 on the anti-diagonal (A1 is Player 1's); the certificate answers F6", "K10 B2 K9 C3 K8 D4 K11 E5 A1", "F6"));
    // f35: a Player 1 item at a Player 2 node (Player 2 has the open four C3-F3 and moves first): mutant 35
    let r = mv("K10 C3 K9 D3 K8 E3 K11 F3 A19");
    let p = root(&r);
    assert_eq!(p.to_move, 2, "f35 root parity");
    assert!(wins_at(&p, 1, cell("K12")) && wins_at(&p, 2, cell("G3")));
    out.push(g("f35-p1-item-at-p2-node", "P1WIN K12 at a node where Player 2 (with an open four) moves", write::cert_bytes(&r, &[(p, p1win(cell("K12")))]), "REJECTED:WrongSide"));
    // f36: a P2D whose default A10 does not win; its own slot is explicit (so DefOnDefault cannot fire) and DEF
    // covers K12, Player 1's only winning cell, where Player 2 blocks: mutant 36
    let r = mv("K10 K7 K9 A1 K8 A3 K11");
    let p = root(&r);
    assert!(!wins_at(&p, 1, cell("A10")) && p1_wins(&p) == vec![cell("K12")]);
    out.push(g("f36-default-not-win", "P2D A10 (not a win) with A10 answered explicitly and DEF on the block K12", write::cert_bytes(&r, &[(p.clone(), p2d_with(&p, cell("A10"), &[(cell("A10"), p1win(cell("K12")))]))]), "REJECTED:DefaultNotWin"));
    // f37: a P2D whose default H5 is Player 2's stone inside Player 1's E5 F5 G5 _ J5 K5 L5: `wins_at` never reads
    // its own cell, so only `legal` refuses it: mutants 36, 37
    let r = mv("K10 H5 E5 A1 F5 A3 G5 A19 J5 C19 K5 T19 L5");
    let p = root(&r);
    assert_eq!(p.to_move, 2, "f37 root parity");
    assert!(wins_at(&p, 1, cell("H5")) && !legal(&p, cell("H5")) && p1_wins(&p).is_empty());
    let mut b = Vec::new();
    write::push_p2d(&mut b, cell("H5"));
    write::push_defrest(&mut b);
    out.push(g("f37-default-occupied", "P2D H5, an occupied cell where `wins_at` alone says Player 1 wins; DEFREST", write::cert_bytes(&r, &[(p, b)]), "REJECTED:DefaultNotWin"));
    // f38: a segment for a full board with Player 2 to move whose body is a P2 with no slots (no reply to refute;
    // P1Wins needs a legal reply); the root's own segment is g01's P1WIN: mutant 38
    let r = mv("K10 K3 K9 K16 K8 G3 K11 N3");
    let mut full = empty_pos();
    for c in 0..NCELLS {
        full.cells[c] = 1 + (c % 2) as u8;
    }
    full.to_move = 2;
    out.push(g("f38-no-replies", "an unreferenced segment: a full board, Player 2 to move, P2 with no slots", write::cert_bytes(&r, &[(full, vec![check::TAG_P2]), (root(&r), p1win(cell("K12")))]), "REJECTED:NoReplies"));
    // f39: g14 with the quarter turns exchanged (REF(1) for J12, REF(3) for L8): mutant 39
    out.push(g("f39-ref-direction", "g14 with s = 1 and s = 3 exchanged (the inverse REF direction)", quarter_turn_cert(true), "REJECTED:RefMismatch"));
    out
}

/// The cell where Player 2 completes five (the first one).
pub fn p2_five_cell(p: &Pos) -> u16 {
    (0..NCELLS as u16).find(|&c| p.cells[c as usize] == EMPTY && five_through(p, c, 2)).expect("no Player 2 five cell")
}

pub fn golden_dir() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join("golden")
}

/// Reads every golden file with golden.txt's expected verdicts: (name, bytes, expected).
pub fn read_goldens() -> Vec<(String, Vec<u8>, String)> {
    let dir = golden_dir();
    let txt = std::fs::read_to_string(dir.join("golden.txt")).expect("golden.txt");
    let mut out = Vec::new();
    for line in txt.lines() {
        let line = line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let mut it = line.split_whitespace();
        let (Some(file), Some(expect)) = (it.next(), it.next()) else { continue };
        let b = std::fs::read(dir.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        out.push((file.to_string(), b, expect.to_string()));
    }
    out
}
