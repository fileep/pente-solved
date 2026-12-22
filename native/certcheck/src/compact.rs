//! Untrusted: compaction (`certcheck compact`, and `pente certify` after writing a file). Drops the anchors
//! (segments, assumptions) that no REF chain from the root segment reaches, typically the segments of subtrees the
//! emitter wrote and then discarded (a Player 1 candidate that failed further down), and renumbers the REFs of the
//! anchors it keeps. Two passes over the input with one segment body in memory at a time: `plan` finds the
//! reachable anchors, `rewrite` copies the header, META and the kept records (bodies re-encoded only for their
//! REF numbers) and writes END with the new anchor count. The output is an ordinary certificate: the trusted
//! checker decides about it like about any other, so a bug here can only make a certificate fail.
//!
//! A REF inside a template (P2T) would have to be renumbered once for every reply the template covers, so a
//! template holding a REF (parsed at the node's first default reply) is refused, as are unknown item tags. The
//! emitter writes neither.
use crate::ast::{self, Default, Item, Slot};
use crate::check::*;
use crate::rules::*;
use std::io::{Read, Write};

/// What compaction found (`plan`) or did (`rewrite`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CompactReport {
    pub anchors_in: u64,
    pub anchors_out: u64,
    pub bytes_in: u64,
    pub bytes_out: u64,
}

impl CompactReport {
    /// Anchors dropped.
    pub fn dropped(&self) -> u64 {
        self.anchors_in - self.anchors_out
    }
}

/// The anchors to keep (by input anchor index) and the counts.
#[derive(Clone, Debug)]
pub struct Plan {
    pub keep: Vec<bool>,
    pub report: CompactReport,
}

enum Rec {
    /// a SEGMENT or ASSUME: its bytes up to the body length field (tag and position), the position, the body
    Anchor { segment: bool, head: Vec<u8>, pos: Pos, body: Vec<u8> },
    /// a META record, all its bytes
    Meta(Vec<u8>),
    End(u64),
}

struct In<R: Read> {
    r: R,
    at: u64,
}

impl<R: Read> In<R> {
    fn take(&mut self, n: usize) -> Result<Vec<u8>, String> {
        let mut v = vec![0u8; n];
        self.r.read_exact(&mut v).map_err(|e| format!("read error at byte {}: {e}", self.at))?;
        self.at += n as u64;
        Ok(v)
    }
}

fn u16_of(b: &[u8]) -> u16 {
    u16::from_le_bytes([b[0], b[1]])
}

fn u32_of(b: &[u8]) -> u32 {
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

/// The header's bytes (magic, version, rules, claim, reserved, the root moves).
fn read_header<R: Read>(inp: &mut In<R>) -> Result<Vec<u8>, String> {
    let mut h = inp.take(16)?;
    if h[..8] != MAGIC {
        return Err("not a certificate (bad magic)".into());
    }
    let n = u16_of(&h[14..16]) as usize;
    h.extend(inp.take(2 * n)?);
    Ok(h)
}

fn read_record<R: Read>(inp: &mut In<R>) -> Result<Rec, String> {
    let start = inp.at;
    let tag = inp.take(1)?[0];
    match tag {
        REC_SEGMENT | REC_ASSUME => {
            let hd = inp.take(3)?;
            let mut head = vec![tag];
            head.extend_from_slice(&hd);
            let mut pos = Pos { cells: [EMPTY; NCELLS], cap1: hd[1], cap2: hd[2], to_move: hd[0] };
            for colour in [1u8, 2] {
                let k = inp.take(2)?;
                head.extend_from_slice(&k);
                let cells = inp.take(2 * u16_of(&k) as usize)?;
                for x in cells.chunks_exact(2) {
                    let c = u16_of(x) as usize;
                    if c >= NCELLS {
                        return Err(format!("record at byte {start}: cell {c} out of range"));
                    }
                    pos.cells[c] = colour;
                }
                head.extend_from_slice(&cells);
            }
            let body = if tag == REC_SEGMENT {
                let n = u32_of(&inp.take(4)?);
                if n == 0 || n > MAX_BODY {
                    return Err(format!("record at byte {start}: body of {n} bytes"));
                }
                inp.take(n as usize)?
            } else {
                Vec::new()
            };
            Ok(Rec::Anchor { segment: tag == REC_SEGMENT, head, pos, body })
        }
        REC_META => {
            let len = inp.take(4)?;
            let n = u32_of(&len);
            if n > MAX_BODY {
                return Err(format!("record at byte {start}: META of {n} bytes"));
            }
            let mut v = vec![REC_META];
            v.extend_from_slice(&len);
            v.extend(inp.take(n as usize)?);
            Ok(Rec::Meta(v))
        }
        REC_END => Ok(Rec::End(u64::from_le_bytes(inp.take(8)?.try_into().unwrap()))),
        t => Err(format!("unknown record tag {t:#04x} at byte {start}")),
    }
}

/// The body of a segment as an item (the whole body must be one item).
fn body_item(passes: bool, body: &[u8], pos: &Pos) -> Result<Item, String> {
    let (it, used) = ast::parse_item(passes, body, pos)?;
    if used != body.len() {
        return Err(format!("{} bytes after the body's item", body.len() - used));
    }
    Ok(it)
}

/// The REF targets in an item at `pos`, in order.
fn refs(passes: bool, it: &Item, pos: &Pos, out: &mut Vec<u32>) -> Result<(), String> {
    match it {
        Item::P1 { m, child } => {
            if (*m as usize) < NCELLS {
                refs(passes, child, &play(pos, *m), out)?;
            }
        }
        Item::P2 { dflt, slots } => {
            let sc = ast::slot_cells(pos, slots);
            if let Default::Template(t) = dflt {
                if let Some(&(cell, _)) = sc.iter().find(|(_, s)| !matches!(s, Slot::Item(_))) {
                    let q = play(pos, cell);
                    if let Ok((ti, _)) = ast::parse_item(passes, t, &q) {
                        let mut inner = Vec::new();
                        refs(passes, &ti, &q, &mut inner)?;
                        if !inner.is_empty() {
                            return Err("a template holds REFs (they would need renumbering per reply): not compacted".into());
                        }
                    }
                }
            }
            for (cell, s) in sc {
                if let Slot::Item(ch) = s {
                    refs(passes, ch, &play(pos, cell), out)?;
                }
            }
            if let Some(ch) = ast::pass_item(pos, slots) {
                refs(passes, ch, &pass(pos), out)?;
            }
        }
        Item::Ref { t, .. } => out.push(*t),
        Item::Raw(_) => return Err("an unknown item tag: not compacted".into()),
        Item::P1Win { .. } | Item::Hole => {}
    }
    Ok(())
}

/// Every REF number t replaced by `map[t]` (u32::MAX: dropped, an error).
fn renumber(it: &mut Item, map: &[u32]) -> Result<(), String> {
    match it {
        Item::P1 { child, .. } => renumber(child, map),
        Item::P2 { slots, .. } => {
            for s in slots.iter_mut() {
                if let Slot::Item(ch) = s {
                    renumber(ch, map)?;
                }
            }
            Ok(())
        }
        Item::Ref { t, .. } => match map.get(*t as usize) {
            Some(&n) if n != u32::MAX => {
                *t = n;
                Ok(())
            }
            _ => Err(format!("a REF to anchor {t}, which is dropped or does not exist")),
        },
        _ => Ok(()),
    }
}

/// Pass 1: which anchors a REF chain from the root segment (the last anchor) reaches.
pub fn plan<R: Read>(r: R) -> Result<Plan, String> {
    let mut inp = In { r, at: 0 };
    let passes = u16_of(&read_header(&mut inp)?[10..12]) == RULES_PASS;
    let mut targets: Vec<Vec<u32>> = Vec::new();
    let mut last_is_segment = false;
    loop {
        match read_record(&mut inp)? {
            Rec::Anchor { segment, pos, body, .. } => {
                let mut t = Vec::new();
                if segment {
                    let it = body_item(passes, &body, &pos).map_err(|e| format!("anchor {}: {e}", targets.len()))?;
                    refs(passes, &it, &pos, &mut t).map_err(|e| format!("anchor {}: {e}", targets.len()))?;
                }
                targets.push(t);
                last_is_segment = segment;
            }
            Rec::Meta(_) => {}
            Rec::End(_) => break,
        }
    }
    let bytes_in = inp.at + std::io::copy(&mut inp.r, &mut std::io::sink()).map_err(|e| e.to_string())?;
    let n = targets.len();
    if n == 0 || !last_is_segment {
        return Err("the last anchor is not a segment (no root segment): not compacted".into());
    }
    let mut keep = vec![false; n];
    let mut stack = vec![n - 1];
    keep[n - 1] = true;
    while let Some(i) = stack.pop() {
        for &t in &targets[i] {
            let t = t as usize;
            if t < n && !keep[t] {
                keep[t] = true;
                stack.push(t);
            }
        }
    }
    let kept = keep.iter().filter(|&&k| k).count() as u64;
    Ok(Plan { keep, report: CompactReport { anchors_in: n as u64, anchors_out: kept, bytes_in, bytes_out: 0 } })
}

/// Pass 2: the certificate without the anchors `plan` did not keep, its REFs renumbered, END's count updated
/// (bytes after END are copied as they are). The input must be the same bytes `plan` read.
pub fn rewrite<R: Read, W: Write>(r: R, mut w: W, plan: &Plan) -> Result<CompactReport, String> {
    let mut inp = In { r, at: 0 };
    let mut out_bytes = 0u64;
    let mut put = |w: &mut W, b: &[u8]| -> Result<(), String> {
        w.write_all(b).map_err(|e| e.to_string())?;
        out_bytes += b.len() as u64;
        Ok(())
    };
    let head = read_header(&mut inp)?;
    let passes = u16_of(&head[10..12]) == RULES_PASS;
    put(&mut w, &head)?;
    let mut map: Vec<u32> = Vec::with_capacity(plan.keep.len());
    let mut next = 0u32;
    loop {
        match read_record(&mut inp)? {
            Rec::Anchor { segment, head, pos, body } => {
                let i = map.len();
                let keep = *plan.keep.get(i).ok_or("more anchors than the plan read")?;
                if !keep {
                    map.push(u32::MAX);
                    continue;
                }
                // a body is re-encoded only when its REF numbers change
                let new_body = if segment {
                    let mut it = body_item(passes, &body, &pos).map_err(|e| format!("anchor {i}: {e}"))?;
                    let mut t = Vec::new();
                    refs(passes, &it, &pos, &mut t)?;
                    if t.iter().all(|&x| map.get(x as usize) == Some(&x)) {
                        body
                    } else {
                        renumber(&mut it, &map).map_err(|e| format!("anchor {i}: {e}"))?;
                        let mut b = Vec::with_capacity(body.len());
                        ast::encode_item(&mut b, &it);
                        b
                    }
                } else {
                    Vec::new()
                };
                map.push(next);
                next += 1;
                put(&mut w, &head)?;
                if segment {
                    put(&mut w, &(new_body.len() as u32).to_le_bytes())?;
                    put(&mut w, &new_body)?;
                }
            }
            Rec::Meta(m) => put(&mut w, &m)?,
            Rec::End(_) => {
                put(&mut w, &[REC_END])?;
                put(&mut w, &(next as u64).to_le_bytes())?;
                break;
            }
        }
    }
    if map.len() != plan.keep.len() {
        return Err("the input changed between the passes".into());
    }
    let mut rest = Vec::new();
    inp.r.read_to_end(&mut rest).map_err(|e| e.to_string())?;
    put(&mut w, &rest)?;
    w.flush().map_err(|e| e.to_string())?;
    let bytes_in = inp.at + rest.len() as u64;
    Ok(CompactReport { anchors_in: plan.keep.len() as u64, anchors_out: next as u64, bytes_in, bytes_out: out_bytes })
}

/// Both passes on a file: writes `output` (always, even when nothing is dropped) and reports.
pub fn compact_file(input: &str, output: &str) -> Result<CompactReport, String> {
    let open = |p: &str| std::fs::File::open(p).map(|f| std::io::BufReader::with_capacity(1 << 20, f)).map_err(|e| format!("{p}: {e}"));
    let p = plan(open(input)?)?;
    let f = std::fs::File::create(output).map_err(|e| format!("{output}: {e}"))?;
    rewrite(open(input)?, std::io::BufWriter::with_capacity(1 << 20, f), &p)
}
