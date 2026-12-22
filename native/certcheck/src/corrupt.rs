//! Untrusted: deliberate corruptions of a certificate (tests and `certcheck corrupt`). Each kind changes one
//! thing; a sound checker must reject the result.
use crate::ast::{self, Cert, Default, Item, Path, Record, Slot};
use crate::rules::*;

pub const KINDS: [&str; 15] = [
    "flip-move",
    "flip-p1",
    "p1-at-p2",
    "drop-reply",
    "false-win",
    "bad-def",
    "bad-ref",
    "extra-def",
    "short-run",
    "root-move",
    "anchor-stone",
    "end-count",
    "trailing",
    "truncate",
    "hole",
];

fn first(c: &Cert, pred: &mut dyn FnMut(&Item, &Pos) -> bool) -> Option<(Path, Pos)> {
    let mut found = None;
    ast::walk(c, &mut |it, pos, path| {
        if found.is_none() && pred(it, pos) {
            found = Some((path.clone(), pos.clone()));
        }
    });
    found
}

/// An empty cell where the side to move (Player 1) does not win at once, other than `not`.
fn quiet_cell(pos: &Pos, not: u16) -> Option<u16> {
    (0..NCELLS as u16).find(|&c| c != not && legal(pos, c) && !wins_at(pos, 1, c))
}

/// The legal cell farthest (Chebyshev) from every stone where Player 1 does not win at once, other than `not`
/// (the smallest such cell on ties): a move that touches nothing.
fn far_cell(pos: &Pos, not: u16) -> Option<u16> {
    let dist = |c: u16| {
        let (x, y) = ((c % 19) as i32, (c / 19) as i32);
        (0..NCELLS as u16).filter(|&o| pos.cells[o as usize] != EMPTY).map(|o| ((o % 19) as i32 - x).abs().max(((o / 19) as i32 - y).abs())).min().unwrap_or(99)
    };
    let mut best: Option<(i32, u16)> = None;
    for c in 0..NCELLS as u16 {
        if c != not && legal(pos, c) && !wins_at(pos, 1, c) {
            let d = dist(c);
            if best.is_none_or(|(bd, _)| d > bd) {
                best = Some((d, c));
            }
        }
    }
    best.map(|(_, c)| c)
}

/// The path of the first plain (non-winning) Player 1 item: `flip-p1` changes its move.
pub fn first_p1(c: &Cert) -> Option<Path> {
    first(c, &mut |it, _| matches!(it, Item::P1 { .. })).map(|(p, _)| p)
}

/// Applies corruption `kind` (one of `KINDS`; `truncate` cuts at byte `arg`, default the middle) to `bytes`.
pub fn corrupt(bytes: &[u8], kind: &str, arg: Option<usize>) -> Result<Vec<u8>, String> {
    let mut c = ast::parse(bytes)?;
    match kind {
        "flip-move" => {
            if let Some((path, pos)) = first(&c, &mut |it, _| matches!(it, Item::P1Win { .. })) {
                let Some(Item::P1Win { m }) = ast::get_mut(&mut c, &path) else { unreachable!() };
                *m = quiet_cell(&pos, *m).ok_or("no quiet cell")?;
            } else if let Some((path, pos)) = first(&c, &mut |it, _| matches!(it, Item::P1 { .. })) {
                let Some(Item::P1 { m, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
                *m = quiet_cell(&pos, *m).ok_or("no quiet cell")?;
            } else {
                return Err("no Player 1 move to flip".into());
            }
        }
        "flip-p1" => {
            // a plain Player 1 move moved to a far quiet cell, its child kept: the child is now read at another
            // position (positions are rebuilt along edges), so the rejection must come from inside the child
            let (path, pos) = first(&c, &mut |it, _| matches!(it, Item::P1 { .. })).ok_or("no plain Player 1 move")?;
            let Some(Item::P1 { m, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            *m = far_cell(&pos, *m).ok_or("no far quiet cell")?;
        }
        "p1-at-p2" => {
            // a P2D node replaced by P1WIN on its default cell: a Player 1 item where Player 2 moves
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::P2 { dflt: Default::Win(_), .. })).ok_or("no P2D node")?;
            let it = ast::get_mut(&mut c, &path).unwrap();
            let Item::P2 { dflt: Default::Win(d), .. } = it else { unreachable!() };
            *it = Item::P1Win { m: *d };
        }
        "drop-reply" => {
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::P2 { slots, .. } if slots.iter().any(|s| matches!(s, Slot::Item(_)))))
                .ok_or("no Player 2 node with an explicit reply")?;
            let Some(Item::P2 { slots, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            let i = slots.iter().position(|s| matches!(s, Slot::Item(_))).unwrap();
            slots.remove(i);
        }
        "false-win" => {
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::P1 { .. })).ok_or("no Player 1 (non-winning) move")?;
            let it = ast::get_mut(&mut c, &path).unwrap();
            let Item::P1 { m, .. } = it else { unreachable!() };
            *it = Item::P1Win { m: *m };
        }
        "bad-def" => {
            // the default moved to a cell where Player 1 does not win and whose own slot is not a DEF: an explicitly
            // answered empty cell, else an occupied cell. Then no DEF slot lands on d (DefOnDefault cannot fire) and
            // the DEF replies are unchanged (they still capture nothing), so only the default's own test
            // (DefaultNotWin) can reject it.
            let (path, pos) = first(&c, &mut |it, _| matches!(it, Item::P2 { dflt: Default::Win(_), .. })).ok_or("no P2D node")?;
            let Some(Item::P2 { dflt: Default::Win(d), slots }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            let explicit: Vec<u16> = ast::slot_cells(&pos, slots).into_iter().filter(|(_, s)| matches!(s, Slot::Item(_))).map(|(x, _)| x).collect();
            let new = explicit
                .iter()
                .copied()
                .find(|&x| legal(&pos, x) && !wins_at(&pos, 1, x))
                .or_else(|| (0..NCELLS as u16).find(|&x| pos.cells[x as usize] != EMPTY && !wins_at(&pos, 1, x)))
                .ok_or("no explicit or occupied non-winning cell")?;
            *d = new;
        }
        "bad-ref" => {
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::Ref { .. })).ok_or("no REF")?;
            let Some(Item::Ref { s, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            *s = (*s + 1) % 8;
        }
        "extra-def" => {
            // a DEF inserted just before the first explicit reply of a Player 2 node with a default: it lands on that
            // reply's cell (runs end where explicit replies start), and every later slot moves by one
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::P2 { dflt: Default::Win(_) | Default::Template(_), slots } if slots.iter().any(|s| matches!(s, Slot::Item(_)))))
                .ok_or("no Player 2 node with a default and an explicit reply")?;
            let Some(Item::P2 { slots, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            let i = slots.iter().position(|s| matches!(s, Slot::Item(_))).unwrap();
            slots.insert(i, Slot::Def);
        }
        "short-run" => {
            // a DEFTO run that covers at least two empty cells now stops before its last one
            let mut target = None;
            ast::walk(&c, &mut |it, pos, path| {
                if target.is_some() {
                    return;
                }
                if let Item::P2 { slots, .. } = it {
                    for (k, (start, sl)) in ast::slot_cells(pos, slots).into_iter().enumerate() {
                        if let Slot::DefTo(e) = sl {
                            if let Some(last) = (start + 1..*e).rev().find(|&x| pos.cells[x as usize] == EMPTY) {
                                target = Some((path.clone(), k, last));
                                return;
                            }
                        }
                    }
                }
            });
            let (path, k, last) = target.ok_or("no DEFTO over two empty cells")?;
            let Some(Item::P2 { slots, .. }) = ast::get_mut(&mut c, &path) else { unreachable!() };
            slots[k] = Slot::DefTo(last);
        }
        "root-move" => {
            let n = c.root_moves.len();
            if n < 2 {
                return Err("root too short".into());
            }
            // move the last root stone to another empty cell that keeps the root a game in progress
            let before = play_root(&c.root_moves[..n - 1]).map_err(|e| format!("{e:?}"))?;
            let old = c.root_moves[n - 1];
            let new = (0..NCELLS as u16).find(|&x| x != old && legal(&before, x) && !wins_at(&before, before.to_move, x)).ok_or("no cell")?;
            c.root_moves[n - 1] = new;
        }
        "anchor-stone" => {
            let rec = c.records.iter_mut().find_map(|r| if let Record::Segment { pos, .. } = r { Some(pos) } else { None }).ok_or("no segment")?;
            let e = (0..NCELLS).rev().find(|&x| rec.cells[x] == EMPTY).ok_or("full")?;
            rec.cells[e] = 2;
        }
        "end-count" => {
            for r in c.records.iter_mut() {
                if let Record::End(n) = r {
                    *n += 1;
                }
            }
        }
        "trailing" => c.trailing.push(0),
        "truncate" => {
            let mut b = ast::encode(&c);
            let at = arg.unwrap_or(b.len() / 2).min(b.len().saturating_sub(1));
            b.truncate(at);
            return Ok(b);
        }
        "hole" => {
            let (path, _) = first(&c, &mut |it, _| matches!(it, Item::P1Win { .. } | Item::P1 { .. })).ok_or("no Player 1 node")?;
            *ast::get_mut(&mut c, &path).unwrap() = Item::Hole;
        }
        _ => return Err(format!("unknown kind {kind} (one of {})", KINDS.join(", "))),
    }
    Ok(ast::encode(&c))
}
