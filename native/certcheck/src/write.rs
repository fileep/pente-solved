//! Untrusted: item encoders and the certificate writer (the emitter and the tests use them). The tag constants
//! live in the trusted `check` module and are imported here, so writer and checker cannot disagree on them.
use crate::check::*;
use crate::rules::{EMPTY, NCELLS, Pos};
use std::io::Write;

/// Player 1 plays m (not a win); the caller appends the child item.
pub fn push_p1(out: &mut Vec<u8>, m: u16) {
    out.push(TAG_P1 | (m >> 8) as u8);
    out.push((m & 0xFF) as u8);
}

/// Player 1 plays m and wins at once.
pub fn push_p1win(out: &mut Vec<u8>, m: u16) {
    out.push(TAG_P1WIN | (m >> 8) as u8);
    out.push((m & 0xFF) as u8);
}

/// A Player 2 node without a default; the caller appends the slots.
pub fn push_p2(out: &mut Vec<u8>) {
    out.push(TAG_P2);
}

/// A Player 2 node with the default winning move d; the caller appends the slots.
pub fn push_p2d(out: &mut Vec<u8>, d: u16) {
    out.push(TAG_P2D);
    out.extend_from_slice(&d.to_le_bytes());
}

/// A Player 2 node with a template item; the caller appends the slots.
pub fn push_p2t(out: &mut Vec<u8>, template: &[u8]) {
    out.push(TAG_P2T);
    out.extend_from_slice(&(template.len() as u32).to_le_bytes());
    out.extend_from_slice(template);
}

/// A reference to anchor t under symmetry s.
pub fn push_ref(out: &mut Vec<u8>, s: u8, t: u32) {
    out.push(TAG_REF);
    out.push(s);
    out.extend_from_slice(&t.to_le_bytes());
}

/// An unproved position (always rejected).
pub fn push_hole(out: &mut Vec<u8>) {
    out.push(TAG_HOLE);
}

pub fn push_def(out: &mut Vec<u8>) {
    out.push(SLOT_DEF);
}

/// DEFTO e: every empty cell before raw cell e takes the default.
pub fn push_defto(out: &mut Vec<u8>, e: u16) {
    out.push(SLOT_DEFTO);
    out.extend_from_slice(&e.to_le_bytes());
}

pub fn push_defrest(out: &mut Vec<u8>) {
    out.push(SLOT_DEFREST);
}

/// How one reply of a Player 2 node is refuted.
pub enum Slot<'a> {
    /// by the node's default
    Def,
    /// by an explicit item (its bytes)
    Item(&'a [u8]),
}

/// Appends the slots of a Player 2 node at `pos`: `slot(r)` for every empty cell r in increasing order, with the
/// default replies merged into DEF / DEFTO (up to the next explicit cell) / DEFREST runs.
pub fn push_slots<'a>(out: &mut Vec<u8>, pos: &Pos, mut slot: impl FnMut(u16) -> Slot<'a>) {
    let empties: Vec<u16> = (0..NCELLS as u16).filter(|&c| pos.cells[c as usize] == EMPTY).collect();
    let kinds: Vec<Slot<'a>> = empties.iter().map(|&r| slot(r)).collect();
    let mut i = 0;
    while i < empties.len() {
        match kinds[i] {
            Slot::Item(b) => {
                out.extend_from_slice(b);
                i += 1;
            }
            Slot::Def => {
                let mut j = i;
                while j < empties.len() && matches!(kinds[j], Slot::Def) {
                    j += 1;
                }
                if j - i == 1 {
                    push_def(out);
                } else if j == empties.len() {
                    push_defrest(out);
                } else {
                    push_defto(out, empties[j]);
                }
                i = j;
            }
        }
    }
}

/// A stored position: to_move, cap1, cap2, then the sorted Player 1 and Player 2 cells.
pub fn encode_position(out: &mut Vec<u8>, pos: &Pos) {
    out.push(pos.to_move);
    out.push(pos.cap1);
    out.push(pos.cap2);
    for colour in [1u8, 2u8] {
        let cells: Vec<u16> = (0..NCELLS as u16).filter(|&c| pos.cells[c as usize] == colour).collect();
        out.extend_from_slice(&(cells.len() as u16).to_le_bytes());
        for c in cells {
            out.extend_from_slice(&c.to_le_bytes());
        }
    }
}

/// The header for `root_moves` (checker cells).
pub fn header(root_moves: &[u16]) -> Vec<u8> {
    header_rules(root_moves, RULES)
}

/// The header with the rules number (`RULES` or `RULES_PASS`).
pub fn header_rules(root_moves: &[u16], rules: u16) -> Vec<u8> {
    let mut h = Vec::with_capacity(16 + 2 * root_moves.len());
    h.extend_from_slice(&MAGIC);
    h.extend_from_slice(&VERSION.to_le_bytes());
    h.extend_from_slice(&rules.to_le_bytes());
    h.push(CLAIM_P1WINS);
    h.push(0);
    h.extend_from_slice(&(root_moves.len() as u16).to_le_bytes());
    for m in root_moves {
        h.extend_from_slice(&m.to_le_bytes());
    }
    h
}

/// Streams a certificate: header, then records as they are produced, then END.
pub struct Writer<W: Write> {
    w: W,
    /// anchor records written (segments and assumptions): the next one's index
    pub anchors: u64,
    pub segments: u64,
    pub bytes: u64,
}

impl<W: Write> Writer<W> {
    pub fn new(w: W, root_moves: &[u16]) -> std::io::Result<Writer<W>> {
        Writer::with_rules(w, root_moves, RULES)
    }
    pub fn with_rules(mut w: W, root_moves: &[u16], rules: u16) -> std::io::Result<Writer<W>> {
        let h = header_rules(root_moves, rules);
        w.write_all(&h)?;
        Ok(Writer { w, anchors: 0, segments: 0, bytes: h.len() as u64 })
    }
    fn put(&mut self, b: &[u8]) -> std::io::Result<()> {
        self.w.write_all(b)?;
        self.bytes += b.len() as u64;
        Ok(())
    }
    /// A META record (skipped by the checker).
    pub fn meta(&mut self, text: &str) -> std::io::Result<()> {
        let mut b = vec![REC_META];
        b.extend_from_slice(&(text.len() as u32).to_le_bytes());
        b.extend_from_slice(text.as_bytes());
        self.put(&b)
    }
    /// A SEGMENT record; returns its anchor index.
    pub fn segment(&mut self, pos: &Pos, body: &[u8]) -> std::io::Result<u32> {
        let mut b = vec![REC_SEGMENT];
        encode_position(&mut b, pos);
        b.extend_from_slice(&(body.len() as u32).to_le_bytes());
        self.put(&b)?;
        self.put(body)?;
        self.segments += 1;
        self.anchors += 1;
        Ok((self.anchors - 1) as u32)
    }
    /// An ASSUME record; returns its anchor index.
    pub fn assume(&mut self, pos: &Pos) -> std::io::Result<u32> {
        let mut b = vec![REC_ASSUME];
        encode_position(&mut b, pos);
        self.put(&b)?;
        self.anchors += 1;
        Ok((self.anchors - 1) as u32)
    }
    /// The END record; returns the inner writer.
    pub fn end(mut self) -> std::io::Result<W> {
        let mut b = vec![REC_END];
        b.extend_from_slice(&self.anchors.to_le_bytes());
        self.put(&b)?;
        self.w.flush()?;
        Ok(self.w)
    }
}

/// A whole certificate in memory: root moves and segments (in order), no META.
pub fn cert_bytes(root_moves: &[u16], segments: &[(Pos, Vec<u8>)]) -> Vec<u8> {
    cert_bytes_rules(root_moves, segments, RULES)
}

/// `cert_bytes` with the rules number.
pub fn cert_bytes_rules(root_moves: &[u16], segments: &[(Pos, Vec<u8>)], rules: u16) -> Vec<u8> {
    let mut w = Writer::with_rules(Vec::new(), root_moves, rules).expect("vec write");
    for (p, b) in segments {
        w.segment(p, b).expect("vec write");
    }
    w.end().expect("vec write")
}
