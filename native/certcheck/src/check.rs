//! TRUSTED. The certificate checker (Lean: PenteCert/Check.lean). Format: docs/lab/cert-format.md.
//!
//! A certificate is a header (the root move list) and a list of records. Each SEGMENT record stores one exact
//! position (its anchor) and a body: one item proving that Player 1 wins from it. Bodies may refer only to EARLIER
//! anchors (`REF`), compared exactly under one of the 8 symmetries; the last anchor must be a segment whose
//! position is the root. An ASSUME record stores a position with no body: the verdict is then conditional on it.
//!
//! Soundness, by induction on the record index i: every anchor j < i satisfies P1Wins (or is an assumption), and
//! an item that checks at position p under those anchors proves P1Wins(p) (induction on the item: P1 -> `step`,
//! P1WIN -> `win`, P2/P2D/P2T -> `all` over every empty cell, which includes every legal reply, and under rules 2 the pass, REF -> the
//! symmetry lemma and the earlier anchor). So the anchor pushed after a body checks satisfies P1Wins, and the last
//! one is the root.
//!
//! Shape for the Lean port: pure functions from (anchors, bytes, offset, position) to the next offset or a reject;
//! the reply loop of a Player 2 node keeps its whole state in (cell, run_end, offset), the arguments of the Lean
//! structural recursion `checkSlots`. No counters, no hooks: holes are always rejected.
use crate::mutant;
use crate::rules::*;
use crate::sym::sym_cell;
use std::io::Read;

pub const MAGIC: [u8; 8] = *b"PENTCERT";
pub const VERSION: u16 = 1;
/// rules 1: docs/lab/cert-format.md section 1 (free opening). Any value but this and `RULES_PASS` is refused.
pub const RULES: u16 = 1;
/// rules 2: rules 1, and Player 2 may also pass (docs/lab/rules-signoff.md). Player 1 never passes: the claim is that
/// Player 1 can force a win, so a right it never uses need not be mentioned. A pass changes only the side to move.
/// At a Player 2 node the pass is refuted by the node's default when it has one (P2D: the winning move d wins at the
/// same board; P2T: the template must also check after the pass), else by one more item after the last slot (P2).
pub const RULES_PASS: u16 = 2;
/// claim 1: Player 1 (who moves first) wins from the root.
pub const CLAIM_P1WINS: u8 = 1;
pub const MAX_ROOT: usize = 400;
/// Item nesting limit: every nesting is a move, and a game has fewer than 400 moves (the measure).
pub const MAX_DEPTH: u32 = 400;
/// Largest segment body, template or meta record (64 MB).
pub const MAX_BODY: u32 = 1 << 26;

pub const REC_SEGMENT: u8 = b'S';
pub const REC_ASSUME: u8 = b'A';
pub const REC_META: u8 = b'M';
pub const REC_END: u8 = b'E';

/// `0x80 | (m >> 8), m & 0xFF`: Player 1 plays m (not a win), one child item follows.
pub const TAG_P1: u8 = 0x80;
/// `0x82 | (m >> 8), m & 0xFF`: Player 1 plays m and wins at once.
pub const TAG_P1WIN: u8 = 0x82;
/// Player 2 to move: one slot per empty cell in increasing order.
pub const TAG_P2: u8 = 0x01;
/// `u16 d`: as P2, with the default winning move d (a DEF slot: the reply captures nothing and is not d).
pub const TAG_P2D: u8 = 0x02;
/// `u8 s, u32 t`: the position equals anchor t's under symmetry s (t earlier than this record).
pub const TAG_REF: u8 = 0x03;
/// reserved for lemma steps (rejected in v1)
pub const TAG_LEMMA: u8 = 0x06;
/// `u32 len, template item (len bytes)`: as P2, with a default item (a DEF slot: the template checks after the reply).
pub const TAG_P2T: u8 = 0x07;
/// an unproved position (emitter output): always rejected
pub const TAG_HOLE: u8 = 0x0F;
/// slot: the next empty cell takes the default
pub const SLOT_DEF: u8 = 0x04;
/// slot `u16 e`: every empty cell from here up to raw cell e (exclusive) takes the default (cell < e <= 361). The end
/// is absolute, so a template's runs line up at a position with one more stone.
pub const SLOT_DEFTO: u8 = 0x05;
/// slot: every remaining empty cell takes the default
pub const SLOT_DEFREST: u8 = 0x08;

/// Why a certificate is rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    BadMagic,
    BadVersion,
    BadRules,
    BadClaim,
    BadReserved,
    RootTooLong,
    RootIllegal(u16),
    RootWins(u16),
    Truncated,
    Io,
    BadRecord(u8),
    BadPosition,
    BodyLength,
    BadTag(u8),
    CellRange,
    WrongSide,
    Illegal,
    MoveWinsUnmarked,
    NotWon,
    P2Wins(u16),
    NoReplies,
    DefWithoutDefault,
    DefaultNotWin,
    DefOnDefault(u16),
    DefCaptures(u16),
    TemplateLength,
    RunRange,
    RefSym,
    RefTarget,
    RefMismatch,
    Lemma,
    Hole,
    Depth,
    EndCount,
    TrailingBytes,
    AssumeNotSmaller,
    NoRootSegment,
    LastNotRoot,
}

/// A rejection: the record (0 = the first record after the header; None for the header), the file offset where
/// that record starts, the offset in its body (items) and the reason.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reject {
    pub record: Option<u64>,
    pub file_offset: u64,
    pub offset: u64,
    pub why: Why,
}

/// What an accepted certificate proves: P1Wins(root), given P1Wins of every assumption (none: unconditional).
#[derive(Clone, Debug)]
pub struct Accepted {
    /// 1, or 2 (Player 2 may pass)
    pub rules: u16,
    pub root_moves: Vec<u16>,
    pub root: Pos,
    pub segments: u64,
    pub assumptions: Vec<Pos>,
    pub bytes: u64,
}

type At<T> = Result<T, (usize, Why)>;

/// The byte at `off`. (Lean: `byteAt`)
fn byte(buf: &[u8], off: usize) -> At<u8> {
    match buf.get(off) {
        Some(&b) => Ok(b),
        None => Err((off, Why::Truncated)),
    }
}

/// A little-endian u16 at `off`.
fn u16le(buf: &[u8], off: usize) -> At<u16> {
    Ok(byte(buf, off)? as u16 | (byte(buf, off + 1)? as u16) << 8)
}

/// A little-endian u32 at `off`.
fn u32le(buf: &[u8], off: usize) -> At<u32> {
    Ok(u16le(buf, off)? as u32 | (u16le(buf, off + 2)? as u32) << 16)
}

/// The default of a Player 2 node: none, a winning move, or a template item (its byte range in the buffer).
#[derive(Clone, Copy, Debug)]
pub enum Dflt {
    None,
    Win(u16),
    Template(usize, usize),
}

/// Whether the derived position d, mapped by symmetry s, is exactly the anchor a: the side to move and both
/// capture counts are equal, and for every cell c, `a.cells[sym_cell(s, c)] == d.cells[c]`. (Lean: `sameUnder`)
pub fn same_under(d: &Pos, s: u8, a: &Pos) -> bool {
    if d.to_move != a.to_move && !mutant(27) {
        return false;
    }
    if (d.cap1 != a.cap1 || d.cap2 != a.cap2) && !mutant(26) {
        return false;
    }
    for c in 0..NCELLS {
        if mutant(39) {
            // mutant: the REF direction inverted (d.cells[sym_cell(s, c)] == a.cells[c]); equal for the involutions
            // (s = 0, 2, 4..7), different for the quarter turns s = 1, 3
            if d.cells[sym_cell(s, c as u16) as usize] != a.cells[c] {
                return false;
            }
            continue;
        }
        if a.cells[sym_cell(s, c as u16) as usize] != d.cells[c] {
            return false;
        }
    }
    true
}

/// Checks one item at `off` proving P1Wins(pos) under `anchors` (`passes`: rules 2); returns the offset after it. (Lean: `checkItem`)
pub fn check_item(passes: bool, anchors: &[Pos], buf: &[u8], off: usize, pos: &Pos, depth: u32) -> At<usize> {
    if depth > MAX_DEPTH {
        return Err((off, Why::Depth));
    }
    let tag = byte(buf, off)?;
    if tag & 0xFC == TAG_P1 {
        let m = ((tag & 1) as u16) << 8 | byte(buf, off + 1)? as u16;
        return check_p1(passes, anchors, buf, off, pos, m, tag & 2 != 0, depth);
    }
    match tag {
        TAG_P2 => check_p2(passes, anchors, buf, off + 1, pos, Dflt::None, depth),
        TAG_P2D => {
            let d = u16le(buf, off + 1)?;
            check_p2(passes, anchors, buf, off + 3, pos, Dflt::Win(d), depth)
        }
        TAG_P2T => {
            let len = u32le(buf, off + 1)? as usize;
            let start = off + 5;
            if len > buf.len().saturating_sub(start) {
                return Err((off, Why::Truncated));
            }
            check_p2(passes, anchors, buf, start + len, pos, Dflt::Template(start, start + len), depth)
        }
        TAG_REF => {
            let s = byte(buf, off + 1)?;
            let t = u32le(buf, off + 2)?;
            match check_ref(anchors, pos, s, t) {
                Ok(()) => Ok(off + 6),
                Err(w) => Err((off, w)),
            }
        }
        TAG_HOLE => Err((off, Why::Hole)),
        TAG_LEMMA => Err((off, Why::Lemma)),
        _ => Err((off, Why::BadTag(tag))),
    }
}

/// A Player 1 node: m must be legal; a P1WIN must win at once, a P1 must not, and its child must check.
/// (Lean: `checkP1`)
fn check_p1(passes: bool, anchors: &[Pos], buf: &[u8], off: usize, pos: &Pos, m: u16, claims_win: bool, depth: u32) -> At<usize> {
    if pos.to_move != 1 && !mutant(35) {
        return Err((off, Why::WrongSide));
    }
    if m as usize >= NCELLS {
        return Err((off, Why::CellRange));
    }
    if !legal(pos, m) {
        return Err((off, Why::Illegal));
    }
    let won = wins_at(pos, 1, m);
    if claims_win {
        if !won && !mutant(31) {
            return Err((off, Why::NotWon));
        }
        Ok(off + 2)
    } else {
        if won {
            return Err((off, Why::MoveWinsUnmarked));
        }
        check_item(passes, anchors, buf, off + 2, &play(pos, m), depth + 1)
    }
}

/// Whether some cell is empty. (Lean: `hasEmpty`)
fn has_empty(pos: &Pos) -> bool {
    for c in 0..NCELLS {
        if pos.cells[c] == EMPTY {
            return true;
        }
    }
    false
}

/// A Player 2 node: for every empty cell r in increasing order, the reply must not win for Player 2, and the
/// next slot must refute it: DEF / DEFTO / DEFREST (the default) or an item proving P1Wins(play pos r).
/// The loop's state (cell, run_end, off) is the argument list of the Lean recursion `checkSlots`.
/// (Lean: `checkP2`)
fn check_p2(passes: bool, anchors: &[Pos], buf: &[u8], off: usize, pos: &Pos, dflt: Dflt, depth: u32) -> At<usize> {
    if pos.to_move != 2 {
        return Err((off, Why::WrongSide));
    }
    if !has_empty(pos) && !mutant(38) {
        return Err((off, Why::NoReplies));
    }
    if let Dflt::Win(d) = dflt {
        if !((legal(pos, d) || mutant(37)) && wins_at(pos, 1, d)) && !mutant(36) {
            return Err((off, Why::DefaultNotWin));
        }
    }
    let mut off = off;
    let mut run_end: usize = 0;
    for cell in 0..NCELLS {
        if pos.cells[cell] != EMPTY {
            continue;
        }
        if (mutant(21) && cell == 360) || (mutant(22) && cell == 0) {
            continue;
        }
        let r = cell as u16;
        if wins_at(pos, 2, r) && !mutant(29) {
            return Err((off, Why::P2Wins(r)));
        }
        if cell < run_end {
            check_default(passes, anchors, buf, off, pos, r, dflt, depth)?;
            continue;
        }
        let tag = byte(buf, off)?;
        if tag == SLOT_DEF {
            check_default(passes, anchors, buf, off, pos, r, dflt, depth)?;
            off += 1;
        } else if tag == SLOT_DEFTO {
            let e = u16le(buf, off + 1)? as usize;
            if e <= cell || e > NCELLS {
                return Err((off, Why::RunRange));
            }
            run_end = e;
            check_default(passes, anchors, buf, off, pos, r, dflt, depth)?;
            off += 3;
        } else if tag == SLOT_DEFREST {
            run_end = NCELLS;
            check_default(passes, anchors, buf, off, pos, r, dflt, depth)?;
            off += 1;
        } else {
            off = check_item(passes, anchors, buf, off, &play(pos, r), depth + 1)?;
        }
    }
    if passes {
        off = check_pass(anchors, buf, off, pos, dflt, depth)?;
    }
    Ok(off)
}

/// Rules 2: Player 2's pass at the node `pos`. A winning move d (tested at `pos` by the caller) wins at once after
/// the pass, because the board and cap1 are the same. A template must check after the pass, all of its bytes. With no
/// default, one item proving P1Wins(pass pos) follows the last slot. Returns the offset after it. (Lean: `checkPass`)
fn check_pass(anchors: &[Pos], buf: &[u8], off: usize, pos: &Pos, dflt: Dflt, depth: u32) -> At<usize> {
    match dflt {
        Dflt::None => {
            if mutant(40) {
                return Ok(off);
            }
            check_item(true, anchors, buf, off, &pass(pos), depth + 1)
        }
        Dflt::Win(_) => Ok(off),
        Dflt::Template(start, end) => {
            if mutant(41) {
                return Ok(off);
            }
            let o = check_item(true, anchors, &buf[..end], start, &pass(pos), depth + 1)?;
            if o != end {
                return Err((o, Why::TemplateLength));
            }
            Ok(off)
        }
    }
}

/// The default refutes reply r (empty cell) at the Player 2 node `pos`. A winning move d: r is not d and captures
/// nothing (then d, which wins for Player 1 at `pos`, still wins after r: r only adds a Player 2 stone on an empty
/// cell other than d, which leaves Player 1's runs through d and cap1 unchanged and can only add capture patterns).
/// A template: the template item checks at the position after r. (Lean: `checkDefault`)
fn check_default(passes: bool, anchors: &[Pos], buf: &[u8], off: usize, pos: &Pos, r: u16, dflt: Dflt, depth: u32) -> At<()> {
    match dflt {
        Dflt::None => Err((off, Why::DefWithoutDefault)),
        Dflt::Win(d) => {
            if r == d && !mutant(24) {
                return Err((off, Why::DefOnDefault(r)));
            }
            if count_caps(pos, r, 2) != 0 && !mutant(23) {
                return Err((off, Why::DefCaptures(r)));
            }
            Ok(())
        }
        Dflt::Template(start, end) => {
            if mutant(30) {
                return Ok(());
            }
            let q = play(pos, r);
            let o = check_item(passes, anchors, &buf[..end], start, &q, depth + 1)?;
            if o != end {
                return Err((o, Why::TemplateLength));
            }
            Ok(())
        }
    }
}

/// A reference: s < 8, t names an earlier anchor, and the position equals it under s. (Lean: `checkRef`)
fn check_ref(anchors: &[Pos], pos: &Pos, s: u8, t: u32) -> Result<(), Why> {
    if s >= 8 {
        return Err(Why::RefSym);
    }
    if t as usize >= anchors.len() {
        return Err(Why::RefTarget);
    }
    if !same_under(pos, s, &anchors[t as usize]) {
        return Err(Why::RefMismatch);
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------------------------
// The file: a fold over records.

/// The checker's state between records. (Lean: `State`)
#[derive(Clone, Debug)]
pub struct State {
    pub rules: u16,
    pub root_moves: Vec<u16>,
    pub root: Pos,
    /// the stored positions of the segments and assumptions read so far, in order
    pub anchors: Vec<Pos>,
    /// which anchors are assumptions
    pub assumed: Vec<bool>,
    pub segments: u64,
    /// the last anchor record was a segment whose position is the root
    pub last_is_root: bool,
}

/// A segment: its body must be exactly one item proving P1Wins(pos) under the earlier anchors; then pos becomes
/// the next anchor. (Lean: `stepSegment`)
pub fn apply_segment(st: &mut State, pos: Pos, body: &[u8]) -> At<()> {
    if mutant(25) {
        st.anchors.push(pos.clone());
        st.assumed.push(false);
    }
    let end = check_item(st.rules == RULES_PASS, &st.anchors, body, 0, &pos, 0)?;
    if end != body.len() {
        return Err((end, Why::BodyLength));
    }
    st.last_is_root = same_under(&pos, 0, &st.root);
    if !mutant(25) {
        st.anchors.push(pos);
        st.assumed.push(false);
    }
    st.segments += 1;
    Ok(())
}

/// An assumption: its measure must be below the root's (so assumptions discharged by other certificates cannot
/// form a cycle); it becomes the next anchor. (Lean: `stepAssume`)
pub fn apply_assume(st: &mut State, pos: Pos) -> Result<(), Why> {
    if measure(&pos) >= measure(&st.root) {
        return Err(Why::AssumeNotSmaller);
    }
    st.anchors.push(pos);
    st.assumed.push(true);
    st.last_is_root = false;
    Ok(())
}

/// The end: the anchor count must match and the last anchor must be the root's segment. (Lean: `finish`)
pub fn finish(st: &State, count: u64) -> Result<(), Why> {
    if count != st.anchors.len() as u64 {
        return Err(Why::EndCount);
    }
    if st.segments == 0 {
        return Err(Why::NoRootSegment);
    }
    if !st.last_is_root && !mutant(28) {
        return Err(Why::LastNotRoot);
    }
    Ok(())
}

/// A reader that counts bytes and maps errors to `Why`.
struct Input<R: Read> {
    r: R,
    at: u64,
}

impl<R: Read> Input<R> {
    fn bytes(&mut self, n: usize) -> Result<Vec<u8>, Why> {
        let mut v = vec![0u8; n];
        self.fill(&mut v)?;
        Ok(v)
    }
    fn fill(&mut self, v: &mut [u8]) -> Result<(), Why> {
        match self.r.read_exact(v) {
            Ok(()) => {
                self.at += v.len() as u64;
                Ok(())
            }
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => Err(Why::Truncated),
            Err(_) => Err(Why::Io),
        }
    }
    fn u8(&mut self) -> Result<u8, Why> {
        let mut b = [0u8; 1];
        self.fill(&mut b)?;
        Ok(b[0])
    }
    fn u16(&mut self) -> Result<u16, Why> {
        let mut b = [0u8; 2];
        self.fill(&mut b)?;
        Ok(u16::from_le_bytes(b))
    }
    fn u32(&mut self) -> Result<u32, Why> {
        let mut b = [0u8; 4];
        self.fill(&mut b)?;
        Ok(u32::from_le_bytes(b))
    }
    fn u64(&mut self) -> Result<u64, Why> {
        let mut b = [0u8; 8];
        self.fill(&mut b)?;
        Ok(u64::from_le_bytes(b))
    }
    /// skips n bytes in bounded pieces
    fn skip(&mut self, n: usize) -> Result<(), Why> {
        let mut left = n;
        let mut buf = [0u8; 4096];
        while left > 0 {
            let k = left.min(buf.len());
            self.fill(&mut buf[..k])?;
            left -= k;
        }
        Ok(())
    }
    /// true at the end of the input
    fn at_eof(&mut self) -> Result<bool, Why> {
        let mut b = [0u8; 1];
        loop {
            match self.r.read(&mut b) {
                Ok(0) => return Ok(true),
                Ok(_) => return Ok(false),
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(_) => return Err(Why::Io),
            }
        }
    }
}

/// A stored position: u8 to_move (1|2), u8 cap1, u8 cap2 (each at most 4), u16 n1 and n1 Player 1 cells, u16 n2
/// and n2 Player 2 cells (each < 361; the lists need not be sorted). (Lean: `decodePos`)
fn read_position<R: Read>(inp: &mut Input<R>) -> Result<Pos, Why> {
    let to_move = inp.u8()?;
    let cap1 = inp.u8()?;
    let cap2 = inp.u8()?;
    if !(to_move == 1 || to_move == 2) || cap1 > 4 || cap2 > 4 {
        return Err(Why::BadPosition);
    }
    let mut pos = Pos { cells: [EMPTY; NCELLS], cap1, cap2, to_move };
    for colour in [1u8, 2u8] {
        let n = inp.u16()?;
        for _ in 0..n {
            let c = inp.u16()?;
            if c as usize >= NCELLS {
                return Err(Why::CellRange);
            }
            pos.cells[c as usize] = colour;
        }
    }
    Ok(pos)
}

/// Checks a whole certificate from `r`, one segment body in memory at a time. (Lean: `checkFile`)
pub fn check_file<R: Read>(r: R) -> Result<Accepted, Reject> {
    let mut inp = Input { r, at: 0 };
    let head = |why: Why| Reject { record: None, file_offset: 0, offset: 0, why };
    let st0 = read_header(&mut inp).map_err(head)?;
    let mut st = st0;
    let mut record: u64 = 0;
    loop {
        let start = inp.at;
        let rej = |why: Why, offset: usize| Reject { record: Some(record), file_offset: start, offset: offset as u64, why };
        let tag = inp.u8().map_err(|w| rej(w, 0))?;
        match tag {
            REC_SEGMENT => {
                let pos = read_position(&mut inp).map_err(|w| rej(w, 0))?;
                let len = inp.u32().map_err(|w| rej(w, 0))?;
                if len == 0 || len > MAX_BODY {
                    return Err(rej(Why::BodyLength, 0));
                }
                let body = inp.bytes(len as usize).map_err(|w| rej(w, 0))?;
                apply_segment(&mut st, pos, &body).map_err(|(o, w)| rej(w, o))?;
            }
            REC_ASSUME => {
                let pos = read_position(&mut inp).map_err(|w| rej(w, 0))?;
                apply_assume(&mut st, pos).map_err(|w| rej(w, 0))?;
            }
            REC_META => {
                let len = inp.u32().map_err(|w| rej(w, 0))?;
                if len > MAX_BODY {
                    return Err(rej(Why::BodyLength, 0));
                }
                inp.skip(len as usize).map_err(|w| rej(w, 0))?;
            }
            REC_END => {
                let count = inp.u64().map_err(|w| rej(w, 0))?;
                finish(&st, count).map_err(|w| rej(w, 0))?;
                if !inp.at_eof().map_err(|w| rej(w, 0))? {
                    return Err(rej(Why::TrailingBytes, 0));
                }
                let assumptions = st.anchors.iter().zip(&st.assumed).filter(|&(_, &a)| a).map(|(p, _)| p.clone()).collect();
                return Ok(Accepted { rules: st.rules, root_moves: st.root_moves, root: st.root, segments: st.segments, assumptions, bytes: inp.at });
            }
            t => return Err(rej(Why::BadRecord(t), 0)),
        }
        record += 1;
    }
}

/// The header: magic, version 1, rules 1 or 2, claim 1, reserved 0, the root moves (each legal, none winning).
/// (Lean: `decodeHeader`)
fn read_header<R: Read>(inp: &mut Input<R>) -> Result<State, Why> {
    let mut magic = [0u8; 8];
    inp.fill(&mut magic)?;
    if magic != MAGIC {
        return Err(Why::BadMagic);
    }
    if inp.u16()? != VERSION {
        return Err(Why::BadVersion);
    }
    let rules = inp.u16()?;
    if rules != RULES && rules != RULES_PASS {
        return Err(Why::BadRules);
    }
    if inp.u8()? != CLAIM_P1WINS {
        return Err(Why::BadClaim);
    }
    if inp.u8()? != 0 {
        return Err(Why::BadReserved);
    }
    let n = inp.u16()? as usize;
    if n > MAX_ROOT {
        return Err(Why::RootTooLong);
    }
    let mut moves = Vec::with_capacity(n);
    for _ in 0..n {
        moves.push(inp.u16()?);
    }
    let root = match play_root(&moves) {
        Ok(p) => p,
        Err(RootError::Illegal(i)) => return Err(Why::RootIllegal(i as u16)),
        Err(RootError::Wins(i)) => return Err(Why::RootWins(i as u16)),
    };
    Ok(State { rules, root_moves: moves, root, anchors: Vec::new(), assumed: Vec::new(), segments: 0, last_is_root: false })
}
