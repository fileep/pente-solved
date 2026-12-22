//! TRUSTED. The rules of Pente as the certificate checker implements them (Lean: PenteCert/Rules.lean).
//!
//! The rules text (docs/lab/cert-format.md section 1, to be signed off by the owner): a 19x19 board; Player 1
//! places the first stone on the centre point K10; then the players alternate, one stone on any empty point (the
//! free opening: no tournament restriction on Player 1's second stone). A player who places a stone so that it and
//! another of its own stones enclose EXACTLY two adjacent enemy stones on a line (X O O X, in any of the 8
//! directions) removes those two stones and scores one captured pair; one stone can capture in several
//! directions at once. Only the player who moves captures: placing a stone into X _ O X (making X O O X with
//! the enemy on both ends) is safe. A player wins at once by having five or more stones in an unbroken line
//! (an overline wins), or by reaching five captured pairs. Nothing else ends the game (no draw rule is needed:
//! a certificate proves a win, and a full board is simply not one).
//!
//! Representation: cells `c = 19*y + x`, x the column (0..19, letters A..T without I), y the row counted from the
//! top (y = 0 is row 19). A19 = 0, T19 = 18, K10 = 180 (`CENTER`), T1 = 360.
//!
//! Shape for the Lean port: plain arrays, pure functions (`play` returns a fresh position), one neighbour function
//! `step(c, d)` (off the board = None) through which every line is read, bounded loops, no hashing, no bit tricks.
//! `wins_at` is evaluated on the position BEFORE the move and never reads the move's own cell: a placed stone
//! only adds a stone of the mover at c, and captures only remove enemy stones (which stop a run of the mover's
//! stones whether present or removed), so this equals the test after the move.
//!
//! `crate::mutant(k)` calls are test-only rule mutants (tests/mutants.rs); without the `mutants` feature they are
//! the constant false and fold away. The Lean port has none.
use crate::mutant;

/// Board side.
pub const N: usize = 19;
/// Number of cells.
pub const NCELLS: usize = 361;
/// K10, the only legal first move.
pub const CENTER: u16 = 180;
/// Cell contents: empty, Player 1, Player 2; `OFF` is what `at` reads off the board.
pub const EMPTY: u8 = 0;
pub const OFF: u8 = 3;

/// A position: the board, the pairs captured by each player and the side to move (1 or 2). This is the WHOLE game
/// state under rules 1 (the free rules are history-independent), which makes exact position comparison sound.
/// A new rules id must define its full state here and `check::same_under` must compare all of it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Pos {
    pub cells: [u8; NCELLS],
    pub cap1: u8,
    pub cap2: u8,
    pub to_move: u8,
}

/// The empty board, Player 1 to move. (Lean: `Pos.empty`)
pub fn empty_pos() -> Pos {
    Pos { cells: [EMPTY; NCELLS], cap1: 0, cap2: 0, to_move: 1 }
}

/// The other player. (Lean: `other`)
pub fn other(p: u8) -> u8 {
    if p == 1 { 2 } else { 1 }
}

/// Pairs captured by p. (Lean: `capOf`)
pub fn cap_of(pos: &Pos, p: u8) -> u32 {
    if p == 1 { pos.cap1 as u32 } else { pos.cap2 as u32 }
}

/// The 8 directions (dx, dy); 2a and 2a+1 are opposite, so axis a (0..4) is the pair (2a, 2a+1): horizontal,
/// vertical, diagonal (down-right), anti-diagonal (up-right). (Lean: `dirs8`)
pub const DIRS8: [(i32, i32); 8] = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)];

/// The neighbour of cell c in direction d, or None off the board (or for c, d out of range). (Lean: `step`)
pub fn step(c: u16, d: usize) -> Option<u16> {
    if c as usize >= NCELLS || d >= 8 {
        return None;
    }
    let (dx, dy) = DIRS8[d];
    if mutant(15) {
        // mutant: rows wrap at the edges (the flat index without a column bound)
        let n = c as i32 + dx + 19 * dy;
        return if (0..NCELLS as i32).contains(&n) { Some(n as u16) } else { None };
    }
    let x = (c as i32) % 19 + dx;
    let y = (c as i32) / 19 + dy;
    if (0..19).contains(&x) && (0..19).contains(&y) { Some((19 * y + x) as u16) } else { None }
}

/// k steps from c in direction d (None once off the board). (Lean: `walk`)
pub fn walk(c: u16, d: usize, k: u32) -> Option<u16> {
    let mut cur = Some(c);
    for _ in 0..k {
        cur = match cur {
            Some(e) => step(e, d),
            None => None,
        };
    }
    cur
}

/// The content of a cell, OFF for None. (Lean: `at`)
pub fn at(pos: &Pos, c: Option<u16>) -> u8 {
    match c {
        Some(e) => pos.cells[e as usize],
        None => OFF,
    }
}

/// Whether p placing at c captures in direction d: enemy stones at 1 and 2 steps, p's own at 3 (read on the
/// position before the move). (Lean: `capturesDir`)
pub fn captures_dir(pos: &Pos, c: u16, d: usize, p: u8) -> bool {
    let o = other(p);
    if mutant(1) || (mutant(11) && p == 2) {
        return false;
    }
    if mutant(14) && at(pos, walk(c, d, 1)) == o && (at(pos, walk(c, d, 2)) == p || (at(pos, walk(c, d, 2)) == o && at(pos, walk(c, d, 3)) == o && at(pos, walk(c, d, 4)) == p)) {
        return true;
    }
    at(pos, walk(c, d, 1)) == o && at(pos, walk(c, d, 2)) == o && at(pos, walk(c, d, 3)) == p
}

/// The number of directions in which p placing at c captures. (Lean: `countCaps`)
pub fn count_caps(pos: &Pos, c: u16, p: u8) -> u32 {
    let mut n = 0;
    for d in 0..8 {
        if mutant(16) && d == 0 {
            continue;
        }
        if captures_dir(pos, c, d, p) {
            n += 1;
        }
    }
    n
}

/// The number of consecutive stones of p from c + d onwards in direction d, at most 4 (c itself is not read).
/// (Lean: `run`)
pub fn run(pos: &Pos, c: u16, d: usize, p: u8) -> u32 {
    let mut n = 0;
    let mut going = true;
    for k in 1..=4 {
        if going && at(pos, walk(c, d, k)) == p {
            n += 1;
        } else {
            going = false;
        }
    }
    n
}

/// Whether p placing at c makes five or more in a row through c. (Lean: `fiveThrough`)
pub fn five_through(pos: &Pos, c: u16, p: u8) -> bool {
    if mutant(13) && p == 2 {
        return false;
    }
    for a in 0..4 {
        if (mutant(3) && a == 3) || (mutant(4) && a == 2) {
            continue;
        }
        // mutants 7-10: one axis ignored for Player 2 only (horizontal, vertical, diagonal, anti-diagonal)
        if p == 2 && ((mutant(7) && a == 0) || (mutant(8) && a == 1) || (mutant(9) && a == 2) || (mutant(10) && a == 3)) {
            continue;
        }
        let len = 1 + run(pos, c, 2 * a, p) + run(pos, c, 2 * a + 1, p);
        if if mutant(2) || (mutant(17) && p == 2) { len == 5 } else { len >= 5 } {
            return true;
        }
    }
    false
}

/// Test-only (mutant 6): the direction in which p's stone placed at c would be taken passively (c and its
/// neighbour of p's colour enclosed by the enemy).
fn passive_dir(pos: &Pos, c: u16, p: u8) -> Option<usize> {
    let o = other(p);
    (0..8).find(|&d| at(pos, walk(c, d, 1)) == p && at(pos, walk(c, d, 2)) == o && at(pos, walk(c, d ^ 1, 1)) == o)
}

/// Whether p placing at c wins at once: the 5th captured pair (or more), or five in a row through c. Evaluated
/// on the position before the move; equal to the test after it (see the module comment). (Lean: `winsAt`)
pub fn wins_at(pos: &Pos, p: u8, c: u16) -> bool {
    if mutant(6) && passive_dir(pos, c, p).is_some() {
        return false;
    }
    let need = if mutant(5) { 6 } else { 5 };
    let caps_win = if mutant(12) && p == 2 { false } else { cap_of(pos, p) + count_caps(pos, c, p) >= need };
    caps_win || five_through(pos, c, p)
}

/// Whether the board holds a stone. (Lean: `hasStone`; the centre is read first only as a shortcut)
pub fn has_stone(pos: &Pos) -> bool {
    if pos.cells[CENTER as usize] != EMPTY {
        return true;
    }
    for c in 0..NCELLS {
        if pos.cells[c] != EMPTY {
            return true;
        }
    }
    false
}

/// Whether the side to move may play c: an empty cell, and on an empty board only K10. (Lean: `legal`)
pub fn legal(pos: &Pos, c: u16) -> bool {
    if mutant(34) {
        return (c as usize) < NCELLS && pos.cells[c as usize] == EMPTY;
    }
    (c as usize) < NCELLS && (mutant(33) || pos.cells[c as usize] == EMPTY) && (c == CENTER || has_stone(pos))
}

/// The position after the side to move plays c (precondition: c < 361 and empty): the stone is placed, every
/// captured pair is removed and counted, and the turn passes. Whether the move won is `wins_at` on `pos`.
/// (Lean: `play`)
pub fn play(pos: &Pos, c: u16) -> Pos {
    let p = pos.to_move;
    let o = other(p);
    let mut q = pos.clone();
    q.cells[c as usize] = p;
    let mut n: u32 = 0;
    for d in 0..8 {
        if captures_dir(pos, c, d, p) {
            if mutant(14) {
                // the mutant's captures remove every enemy stone up to p's
                let mut k = 1;
                while at(pos, walk(c, d, k)) == o {
                    if let Some(e) = walk(c, d, k) {
                        q.cells[e as usize] = EMPTY;
                    }
                    k += 1;
                }
                n += 1;
                continue;
            }
            if let Some(e) = walk(c, d, 1) {
                q.cells[e as usize] = EMPTY;
            }
            if let Some(e) = walk(c, d, 2) {
                q.cells[e as usize] = EMPTY;
            }
            n += 1;
        }
    }
    if mutant(6) {
        if let Some(d) = passive_dir(pos, c, p) {
            q.cells[c as usize] = EMPTY;
            if let Some(e) = walk(c, d, 1) {
                q.cells[e as usize] = EMPTY;
            }
            if o == 1 { q.cap1 = q.cap1.saturating_add(1) } else { q.cap2 = q.cap2.saturating_add(1) }
        }
    }
    if p == 1 {
        q.cap1 = (q.cap1 as u32 + n).min(255) as u8;
    } else {
        q.cap2 = (q.cap2 as u32 + n).min(255) as u8;
    }
    q.to_move = o;
    q
}

/// The position after the side to move passes: only the turn changes (rules 2; only Player 2's passes are ever
/// asked about). (Lean: `pass`)
pub fn pass(pos: &Pos) -> Pos {
    let mut q = pos.clone();
    q.to_move = other(pos.to_move);
    q
}

/// Why a root move list is not a game in progress.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RootError {
    /// move i is not legal
    Illegal(usize),
    /// move i wins (the game would be over)
    Wins(usize),
}

/// The position after `moves` from the empty board: each must be legal and must not win. (Lean: `playRoot`)
pub fn play_root(moves: &[u16]) -> Result<Pos, RootError> {
    let mut pos = empty_pos();
    for (i, &m) in moves.iter().enumerate() {
        if !legal(&pos, m) {
            return Err(RootError::Illegal(i));
        }
        if wins_at(&pos, pos.to_move, m) {
            return Err(RootError::Wins(i));
        }
        pos = play(&pos, m);
    }
    Ok(pos)
}

/// The measure that drops by exactly 1 on every move: empty cells + 2 * (10 - cap1 - cap2) (an integer; caps are
/// at most 4 in every position the checker reads). (Lean: `measure`)
pub fn measure(pos: &Pos) -> i64 {
    let mut empties: i64 = 0;
    for c in 0..NCELLS {
        if pos.cells[c] == EMPTY {
            empties += 1;
        }
    }
    empties + 2 * (10 - pos.cap1 as i64 - pos.cap2 as i64)
}

/// "K10" for 180. TRUSTED as output: the ACCEPTED line states the root with these names (it also prints the raw
/// cell numbers, which are what `playRoot` reads). Pinned by tests/rules.rs (`cell_numbering`: explicit names and
/// the round trip of all 361 cells) and by the engine test `symmetry_tables_equal` (equal to board.rs `cell_name`
/// for every cell).
pub fn cell_name(c: u16) -> String {
    const COLS: &[u8] = b"ABCDEFGHJKLMNOPQRST";
    if c as usize >= NCELLS {
        return format!("#{c}");
    }
    format!("{}{}", COLS[c as usize % 19] as char, 19 - c as usize / 19)
}

/// Untrusted helper: "K10" to 180 (letters A..T without I, any case).
pub fn parse_cell(s: &str) -> Option<u16> {
    const COLS: &[u8] = b"ABCDEFGHJKLMNOPQRST";
    let s = s.trim().to_ascii_uppercase();
    let b = s.as_bytes();
    let first = *b.first()?;
    let x = COLS.iter().position(|&c| c == first)?;
    let r: usize = s[1..].parse().ok()?;
    if !(1..=19).contains(&r) {
        return None;
    }
    Some((19 * (19 - r) + x) as u16)
}

/// Untrusted helper: a move list "K10 L11" or "K10,L11".
pub fn parse_moves(s: &str) -> Option<Vec<u16>> {
    s.split(|c: char| c == ' ' || c == ',').filter(|t| !t.is_empty()).map(parse_cell).collect()
}
