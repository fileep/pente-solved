//! Untrusted: a certificate as a tree (parse, walk with positions, edit, encode back). For tests (corruptions,
//! goldens), `certcheck dump` and `certcheck corrupt`. Parsing replays the positions with `rules::play` only to
//! know how many slots a Player 2 node has; it checks nothing else. Templates stay raw bytes.
use crate::check::*;
use crate::rules::*;
use crate::write;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    P1 { m: u16, child: Box<Item> },
    P1Win { m: u16 },
    P2 { dflt: Default, slots: Vec<Slot> },
    Ref { s: u8, t: u32 },
    Hole,
    /// a lemma tag or anything unknown: the rest of the bytes as they were (encoded back verbatim)
    Raw(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Default {
    None,
    Win(u16),
    Template(Vec<u8>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Slot {
    Def,
    DefTo(u16),
    DefRest,
    Item(Item),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Record {
    Segment { pos: Pos, body: Item },
    Assume { pos: Pos },
    Meta(Vec<u8>),
    End(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cert {
    /// 1, or 2 (Player 2 may pass: a P2 node without a default has one more `Slot::Item` after its last reply)
    pub rules: u16,
    pub root_moves: Vec<u16>,
    pub records: Vec<Record>,
    /// bytes after END (normally none)
    pub trailing: Vec<u8>,
}

struct Rd<'a> {
    b: &'a [u8],
    at: usize,
    /// rules 2
    passes: bool,
}

impl<'a> Rd<'a> {
    fn u8(&mut self) -> Result<u8, String> {
        let v = *self.b.get(self.at).ok_or_else(|| format!("truncated at {}", self.at))?;
        self.at += 1;
        Ok(v)
    }
    fn u16(&mut self) -> Result<u16, String> {
        Ok(self.u8()? as u16 | (self.u8()? as u16) << 8)
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(self.u16()? as u32 | (self.u16()? as u32) << 16)
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(self.u32()? as u64 | (self.u32()? as u64) << 32)
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.b.len() - self.at < n {
            return Err(format!("truncated at {}", self.at));
        }
        let s = &self.b[self.at..self.at + n];
        self.at += n;
        Ok(s)
    }
}

fn parse_pos(r: &mut Rd) -> Result<Pos, String> {
    let to_move = r.u8()?;
    let cap1 = r.u8()?;
    let cap2 = r.u8()?;
    let mut pos = Pos { cells: [EMPTY; NCELLS], cap1, cap2, to_move };
    for colour in [1u8, 2u8] {
        let n = r.u16()?;
        for _ in 0..n {
            let c = r.u16()? as usize;
            if c >= NCELLS {
                return Err(format!("cell {c} out of range"));
            }
            pos.cells[c] = colour;
        }
    }
    Ok(pos)
}

/// Parses one item at the start of `b` (at position `pos`); returns it and its length.
pub fn parse_item(passes: bool, b: &[u8], pos: &Pos) -> Result<(Item, usize), String> {
    let mut r = Rd { b, at: 0, passes };
    let it = item(&mut r, pos, 0)?;
    Ok((it, r.at))
}

fn item(r: &mut Rd, pos: &Pos, depth: u32) -> Result<Item, String> {
    if depth > MAX_DEPTH + 1 {
        return Err("too deep".into());
    }
    let tag = r.u8()?;
    if tag & 0xFC == TAG_P1 {
        let m = ((tag & 1) as u16) << 8 | r.u8()? as u16;
        if tag & 2 != 0 {
            return Ok(Item::P1Win { m });
        }
        if m as usize >= NCELLS {
            return Err(format!("move {m} out of range"));
        }
        let q = play(pos, m);
        return Ok(Item::P1 { m, child: Box::new(item(r, &q, depth + 1)?) });
    }
    match tag {
        TAG_P2 => p2(r, pos, Default::None, depth),
        TAG_P2D => {
            let d = r.u16()?;
            p2(r, pos, Default::Win(d), depth)
        }
        TAG_P2T => {
            let n = r.u32()? as usize;
            let t = r.take(n)?.to_vec();
            p2(r, pos, Default::Template(t), depth)
        }
        TAG_REF => {
            let s = r.u8()?;
            let t = r.u32()?;
            Ok(Item::Ref { s, t })
        }
        TAG_HOLE => Ok(Item::Hole),
        _ => {
            r.at -= 1;
            let rest = r.take(r.b.len() - r.at)?.to_vec();
            Ok(Item::Raw(rest))
        }
    }
}

fn p2(r: &mut Rd, pos: &Pos, dflt: Default, depth: u32) -> Result<Item, String> {
    let mut slots = Vec::new();
    let mut run_end = 0usize;
    for cell in 0..NCELLS {
        if pos.cells[cell] != EMPTY || cell < run_end {
            continue;
        }
        let tag = *r.b.get(r.at).ok_or_else(|| format!("truncated at {}", r.at))?;
        if tag == SLOT_DEF {
            r.at += 1;
            slots.push(Slot::Def);
        } else if tag == SLOT_DEFTO {
            r.at += 1;
            let e = r.u16()?;
            run_end = e as usize;
            slots.push(Slot::DefTo(e));
        } else if tag == SLOT_DEFREST {
            r.at += 1;
            run_end = NCELLS;
            slots.push(Slot::DefRest);
        } else {
            let q = play(pos, cell as u16);
            slots.push(Slot::Item(item(r, &q, depth + 1)?));
        }
    }
    if r.passes && dflt == Default::None {
        slots.push(Slot::Item(item(r, &pass(pos), depth + 1)?));
    }
    Ok(Item::P2 { dflt, slots })
}

/// Parses a whole certificate.
pub fn parse(b: &[u8]) -> Result<Cert, String> {
    let passes = false; // set from the header below
    let mut r = Rd { b, at: 0, passes };
    if r.take(8)? != MAGIC {
        return Err("bad magic".into());
    }
    let _version = r.u16()?;
    let rules = r.u16()?;
    r.passes = rules == RULES_PASS;
    let _claim = r.u8()?;
    let _res = r.u8()?;
    let n = r.u16()? as usize;
    let mut root_moves = Vec::with_capacity(n);
    for _ in 0..n {
        root_moves.push(r.u16()?);
    }
    let mut records = Vec::new();
    loop {
        let tag = r.u8()?;
        match tag {
            REC_SEGMENT => {
                let pos = parse_pos(&mut r)?;
                let len = r.u32()? as usize;
                let body = r.take(len)?;
                let (it, used) = parse_item(r.passes, body, &pos)?;
                if used != len {
                    return Err(format!("segment {} body has {} bytes after its item", records.len(), len - used));
                }
                records.push(Record::Segment { pos, body: it });
            }
            REC_ASSUME => records.push(Record::Assume { pos: parse_pos(&mut r)? }),
            REC_META => {
                let len = r.u32()? as usize;
                records.push(Record::Meta(r.take(len)?.to_vec()));
            }
            REC_END => {
                records.push(Record::End(r.u64()?));
                let trailing = b[r.at..].to_vec();
                return Ok(Cert { rules, root_moves, records, trailing });
            }
            t => return Err(format!("unknown record tag {t:#04x} at {}", r.at - 1)),
        }
    }
}

/// Encodes one item.
pub fn encode_item(out: &mut Vec<u8>, it: &Item) {
    match it {
        Item::P1 { m, child } => {
            write::push_p1(out, *m);
            encode_item(out, child);
        }
        Item::P1Win { m } => write::push_p1win(out, *m),
        Item::P2 { dflt, slots } => {
            match dflt {
                Default::None => write::push_p2(out),
                Default::Win(d) => write::push_p2d(out, *d),
                Default::Template(t) => write::push_p2t(out, t),
            }
            for s in slots {
                match s {
                    Slot::Def => write::push_def(out),
                    Slot::DefTo(e) => write::push_defto(out, *e),
                    Slot::DefRest => write::push_defrest(out),
                    Slot::Item(i) => encode_item(out, i),
                }
            }
        }
        Item::Ref { s, t } => write::push_ref(out, *s, *t),
        Item::Hole => write::push_hole(out),
        Item::Raw(b) => out.extend_from_slice(b),
    }
}

/// Encodes a whole certificate (records as they are: END keeps its stored count).
pub fn encode(c: &Cert) -> Vec<u8> {
    let mut out = write::header_rules(&c.root_moves, c.rules);
    for rec in &c.records {
        match rec {
            Record::Segment { pos, body } => {
                out.push(REC_SEGMENT);
                write::encode_position(&mut out, pos);
                let mut b = Vec::new();
                encode_item(&mut b, body);
                out.extend_from_slice(&(b.len() as u32).to_le_bytes());
                out.extend_from_slice(&b);
            }
            Record::Assume { pos } => {
                out.push(REC_ASSUME);
                write::encode_position(&mut out, pos);
            }
            Record::Meta(m) => {
                out.push(REC_META);
                out.extend_from_slice(&(m.len() as u32).to_le_bytes());
                out.extend_from_slice(m);
            }
            Record::End(n) => {
                out.push(REC_END);
                out.extend_from_slice(&n.to_le_bytes());
            }
        }
    }
    out.extend_from_slice(&c.trailing);
    out
}

/// One step of a path into an item: the child of a P1 node, or slot i of a Player 2 node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Child,
    Slot(usize),
}

/// Where an item sits: the record index and the steps from the segment's body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub record: usize,
    pub steps: Vec<Step>,
}

/// Calls `f(item, position, path)` for every item of every segment in preorder (templates excluded).
pub fn walk(c: &Cert, f: &mut dyn FnMut(&Item, &Pos, &Path)) {
    for (ri, rec) in c.records.iter().enumerate() {
        if let Record::Segment { pos, body } = rec {
            let mut path = Path { record: ri, steps: Vec::new() };
            walk_item(body, pos, &mut path, f);
        }
    }
}

fn walk_item(it: &Item, pos: &Pos, path: &mut Path, f: &mut dyn FnMut(&Item, &Pos, &Path)) {
    f(it, pos, path);
    match it {
        Item::P1 { m, child } if (*m as usize) < NCELLS => {
            let q = play(pos, *m);
            path.steps.push(Step::Child);
            walk_item(child, &q, path, f);
            path.steps.pop();
        }
        Item::P2 { slots, .. } => {
            for (i, (cell, s)) in slot_cells(pos, slots).into_iter().enumerate() {
                if let Slot::Item(ch) = s {
                    let q = play(pos, cell);
                    path.steps.push(Step::Slot(i));
                    walk_item(ch, &q, path, f);
                    path.steps.pop();
                }
            }
            if let Some(ch) = pass_item(pos, slots) {
                path.steps.push(Step::Slot(slot_cells(pos, slots).len()));
                walk_item(ch, &pass(pos), path, f);
                path.steps.pop();
            }
        }
        _ => {}
    }
}

/// The first reply cell of each slot of a Player 2 node at `pos` (as the checker assigns them).
pub fn slot_cells<'a>(pos: &Pos, slots: &'a [Slot]) -> Vec<(u16, &'a Slot)> {
    let mut out = Vec::new();
    let mut run_end = 0usize;
    let mut k = 0;
    for cell in 0..NCELLS {
        if pos.cells[cell] != EMPTY || cell < run_end {
            continue;
        }
        let Some(s) = slots.get(k) else { break };
        k += 1;
        match s {
            Slot::DefTo(e) => run_end = *e as usize,
            Slot::DefRest => run_end = NCELLS,
            _ => {}
        }
        out.push((cell as u16, s));
    }
    out
}

/// The item after Player 2's pass: the slot beyond the last reply (rules 2, a node without a default).
pub fn pass_item<'a>(pos: &Pos, slots: &'a [Slot]) -> Option<&'a Item> {
    match slots.get(slot_cells(pos, slots).len()) {
        Some(Slot::Item(x)) => Some(x),
        _ => None,
    }
}

/// The item at `path`.
pub fn get_mut<'a>(c: &'a mut Cert, path: &Path) -> Option<&'a mut Item> {
    let Record::Segment { body, .. } = c.records.get_mut(path.record)? else { return None };
    let mut it = body;
    for st in &path.steps {
        it = match (it, st) {
            (Item::P1 { child, .. }, Step::Child) => child,
            (Item::P2 { slots, .. }, Step::Slot(i)) => match slots.get_mut(*i)? {
                Slot::Item(x) => x,
                _ => return None,
            },
            _ => return None,
        };
    }
    Some(it)
}

/// The position at `path` (replayed from the segment's stored position).
pub fn pos_at(c: &Cert, path: &Path) -> Option<Pos> {
    let Record::Segment { pos, body } = c.records.get(path.record)? else { return None };
    let mut pos = pos.clone();
    let mut it = body;
    for st in &path.steps {
        match (it, st) {
            (Item::P1 { m, child }, Step::Child) => {
                pos = play(&pos, *m);
                it = child;
            }
            (Item::P2 { slots, .. }, Step::Slot(i)) => {
                let sc = slot_cells(&pos, slots);
                it = if *i == sc.len() {
                    let x = pass_item(&pos, slots)?;
                    pos = pass(&pos);
                    x
                } else {
                    let (cell, s) = sc.get(*i)?;
                    let Slot::Item(x) = s else { return None };
                    pos = play(&pos, *cell);
                    x
                };
            }
            _ => return None,
        }
    }
    Some(pos)
}

/// The body offset of the item at `path` (where the checker reads its tag), or None if the path leads nowhere.
pub fn offset_of(c: &Cert, path: &Path) -> Option<usize> {
    let Record::Segment { pos, body } = c.records.get(path.record)? else { return None };
    let mut pos = pos.clone();
    let mut it = body;
    let mut at = 0usize;
    for st in &path.steps {
        match (it, st) {
            (Item::P1 { m, child }, Step::Child) => {
                pos = play(&pos, *m);
                at += 2;
                it = child;
            }
            (Item::P2 { dflt, slots }, Step::Slot(i)) => {
                at += match dflt {
                    Default::None => 1,
                    Default::Win(_) => 3,
                    Default::Template(t) => 5 + t.len(),
                };
                let sc = slot_cells(&pos, slots);
                for (_, s) in sc.iter().take(*i) {
                    at += match s {
                        Slot::Def | Slot::DefRest => 1,
                        Slot::DefTo(_) => 3,
                        Slot::Item(x) => item_len(x),
                    };
                }
                it = if *i == sc.len() {
                    let x = pass_item(&pos, slots)?;
                    pos = pass(&pos);
                    x
                } else {
                    let (cell, s) = sc.get(*i)?;
                    let Slot::Item(x) = s else { return None };
                    pos = play(&pos, *cell);
                    x
                };
            }
            _ => return None,
        }
    }
    Some(at)
}

/// The records of a certificate's bytes as (tag, first byte, end byte), framing only (nothing decoded or checked);
/// the header is not a record. For tests that ask where a byte sits (inside META or not).
pub fn record_spans(b: &[u8]) -> Result<Vec<(u8, usize, usize)>, String> {
    let passes = false; // framing only
    let mut r = Rd { b, at: 0, passes };
    r.take(14)?;
    let n = r.u16()? as usize;
    r.take(2 * n)?;
    let mut out = Vec::new();
    loop {
        let start = r.at;
        let tag = r.u8()?;
        match tag {
            REC_SEGMENT | REC_ASSUME => {
                r.take(3)?;
                for _ in 0..2 {
                    let k = r.u16()? as usize;
                    r.take(2 * k)?;
                }
                if tag == REC_SEGMENT {
                    let len = r.u32()? as usize;
                    r.take(len)?;
                }
            }
            REC_META => {
                let len = r.u32()? as usize;
                r.take(len)?;
            }
            REC_END => {
                r.u64()?;
                out.push((tag, start, r.at));
                return Ok(out);
            }
            t => return Err(format!("unknown record tag {t:#04x} at {start}")),
        }
        out.push((tag, start, r.at));
    }
}

/// The encoded length of an item.
pub fn item_len(it: &Item) -> usize {
    let mut b = Vec::new();
    encode_item(&mut b, it);
    b.len()
}

/// A readable dump of a certificate (positions as move lists of stones are not printed; cells by name).
pub fn dump(c: &Cert, max_lines: usize) -> String {
    let mut out = String::new();
    out += &format!("root ({} moves): {}\n", c.root_moves.len(), c.root_moves.iter().map(|&m| cell_name(m)).collect::<Vec<_>>().join(" "));
    let mut lines = 0usize;
    let mut anchor = 0usize;
    for (ri, rec) in c.records.iter().enumerate() {
        match rec {
            Record::Segment { pos, body } => {
                out += &format!(
                    "record {ri} SEGMENT anchor {anchor}: to move {}, caps {}/{}, {} + {} stones, body {} bytes\n",
                    pos.to_move,
                    pos.cap1,
                    pos.cap2,
                    pos.cells.iter().filter(|&&v| v == 1).count(),
                    pos.cells.iter().filter(|&&v| v == 2).count(),
                    item_len(body)
                );
                anchor += 1;
                dump_item(&mut out, body, pos, 1, 0, &mut lines, max_lines);
            }
            Record::Assume { pos } => {
                out += &format!("record {ri} ASSUME anchor {anchor}: to move {}, caps {}/{}\n", pos.to_move, pos.cap1, pos.cap2);
                anchor += 1;
            }
            Record::Meta(m) => out += &format!("record {ri} META {} bytes: {}\n", m.len(), String::from_utf8_lossy(&m[..m.len().min(400)])),
            Record::End(n) => out += &format!("record {ri} END {n} anchors\n"),
        }
    }
    if !c.trailing.is_empty() {
        out += &format!("{} trailing bytes\n", c.trailing.len());
    }
    out
}

fn dump_item(out: &mut String, it: &Item, pos: &Pos, ind: usize, off: usize, lines: &mut usize, max: usize) {
    if *lines >= max {
        if *lines == max {
            *out += "  ...\n";
            *lines += 1;
        }
        return;
    }
    *lines += 1;
    let pad = "  ".repeat(ind);
    match it {
        Item::P1 { m, child } => {
            *out += &format!("{pad}@{off} P1 {}\n", cell_name(*m));
            if (*m as usize) < NCELLS {
                dump_item(out, child, &play(pos, *m), ind + 1, off + 2, lines, max);
            }
        }
        Item::P1Win { m } => *out += &format!("{pad}@{off} P1WIN {}\n", cell_name(*m)),
        Item::P2 { dflt, slots } => {
            let (head, hl) = match dflt {
                Default::None => ("P2".to_string(), 1),
                Default::Win(d) => (format!("P2D {}", cell_name(*d)), 3),
                Default::Template(t) => (format!("P2T ({} template bytes)", t.len()), 5 + t.len()),
            };
            let empties = pos.cells.iter().filter(|&&v| v == EMPTY).count();
            *out += &format!("{pad}@{off} {head}: {empties} replies, {} slots\n", slots.len());
            let mut o = off + hl;
            for (cell, s) in slot_cells(pos, slots) {
                match s {
                    Slot::Def => o += 1,
                    Slot::DefTo(_) => o += 3,
                    Slot::DefRest => o += 1,
                    Slot::Item(x) => {
                        if *lines < max {
                            *out += &format!("{pad}  reply {}:\n", cell_name(cell));
                        }
                        dump_item(out, x, &play(pos, cell), ind + 2, o, lines, max);
                        o += item_len(x);
                    }
                }
            }
            if let Some(x) = pass_item(pos, slots) {
                if *lines < max {
                    *out += &format!("{pad}  pass:\n");
                }
                dump_item(out, x, &pass(pos), ind + 2, o, lines, max);
            }
        }
        Item::Ref { s, t } => *out += &format!("{pad}@{off} REF anchor {t} under symmetry {s}\n"),
        Item::Hole => *out += &format!("{pad}@{off} HOLE\n"),
        Item::Raw(b) => *out += &format!("{pad}@{off} RAW {} bytes (tag {:#04x})\n", b.len(), b.first().copied().unwrap_or(0)),
    }
}

/// What sits at body offset `off` of record `record` (the checker's REJECTED line names both): the record's
/// stored position, the moves from it down to the deepest item whose bytes hold `off`, and that item (at a Player 2
/// node, the reply whose slot starts at or holds `off`; a rejection inside a run of defaults is reported at the
/// slot after the run, and its reason names the reply). A reading aid for `certcheck dump --at`; it decides nothing.
pub fn locate(c: &Cert, record: usize, off: usize) -> Result<String, String> {
    let rec = c.records.get(record).ok_or_else(|| format!("no record {record} ({} records)", c.records.len()))?;
    let anchor = c.records[..record].iter().filter(|r| matches!(r, Record::Segment { .. } | Record::Assume { .. })).count();
    let Record::Segment { pos, body } = rec else {
        return Ok(format!("record {record} is not a segment ({})", match rec {
            Record::Assume { .. } => "an assumption",
            Record::Meta(_) => "a META record",
            _ => "END",
        }));
    };
    let stones = |p: &Pos, v: u8| (0..NCELLS as u16).filter(|&x| p.cells[x as usize] == v).map(cell_name).collect::<Vec<_>>().join(" ");
    let mut out = format!(
        "record {record} = segment, anchor {anchor}: to move {}, caps {}/{}, Player 1 [{}], Player 2 [{}]\n",
        pos.to_move,
        pos.cap1,
        pos.cap2,
        stones(pos, 1),
        stones(pos, 2)
    );
    if let Ok(root) = play_root(&c.root_moves) {
        if &root == pos {
            out += &format!("  (the root position, after \"{}\")\n", c.root_moves.iter().map(|&m| cell_name(m)).collect::<Vec<_>>().join(" "));
        }
    }
    let mut moves: Vec<String> = Vec::new();
    let what = locate_item(body, pos, 0, off, &mut moves);
    out += &format!("  moves from the anchor: {}\n", if moves.is_empty() { "(none)".to_string() } else { moves.join(" ") });
    out += &format!("  at body offset {off}: {what}\n");
    Ok(out)
}

fn locate_item(it: &Item, pos: &Pos, at: usize, off: usize, moves: &mut Vec<String>) -> String {
    match it {
        Item::P1 { m, child } => {
            if off < at + 2 || *m as usize >= NCELLS {
                return format!("P1 {} (Player 1 to move: {})", cell_name(*m), if pos.to_move == 1 { "yes" } else { "no" });
            }
            moves.push(format!("{}(P1)", cell_name(*m)));
            locate_item(child, &play(pos, *m), at + 2, off, moves)
        }
        Item::P1Win { m } => format!("P1WIN {}", cell_name(*m)),
        Item::P2 { dflt, slots } => {
            let (head, hl) = match dflt {
                Default::None => ("P2".to_string(), 1),
                Default::Win(d) => (format!("P2D {}", cell_name(*d)), 3),
                Default::Template(t) => (format!("P2T ({} template bytes)", t.len()), 5 + t.len()),
            };
            if off < at + hl {
                if matches!(dflt, Default::Template(_)) && off >= at + 5 {
                    return format!("inside the template of the {head} at offset {at} (it is checked after every DEF reply)");
                }
                return format!("{head} node (Player 2 to move: {})", if pos.to_move == 2 { "yes" } else { "no" });
            }
            let mut o = at + hl;
            for (cell, s) in slot_cells(pos, slots) {
                let sl = match s {
                    Slot::Def | Slot::DefRest => 1,
                    Slot::DefTo(_) => 3,
                    Slot::Item(x) => item_len(x),
                };
                if off < o + sl {
                    return match s {
                        Slot::Item(x) => {
                            moves.push(format!("{}(reply)", cell_name(cell)));
                            let inner = locate_item(x, &play(pos, cell), o, off, moves);
                            if off == o {
                                // a reason about a reply (P2Wins, DefCaptures, ...) inside a run is reported where
                                // the next slot starts
                                format!("{inner}; the slot of reply {} at the {head} node starts here", cell_name(cell))
                            } else {
                                inner
                            }
                        }
                        Slot::Def => format!("the DEF slot of reply {} at the {head} node", cell_name(cell)),
                        Slot::DefTo(e) => format!("the DEFTO slot from reply {} up to cell {} at the {head} node", cell_name(cell), cell_name(*e)),
                        Slot::DefRest => format!("the DEFREST slot from reply {} at the {head} node", cell_name(cell)),
                    };
                }
                o += sl;
            }
            if let Some(x) = pass_item(pos, slots) {
                moves.push("pass(reply)".to_string());
                return locate_item(x, &pass(pos), o, off, moves);
            }
            format!("past the last slot of the {head} node (the slots end at offset {o})")
        }
        Item::Ref { s, t } => format!("REF anchor {t} under symmetry {s}"),
        Item::Hole => "HOLE".to_string(),
        Item::Raw(b) => format!("unknown tag {:#04x}", b.first().copied().unwrap_or(0)),
    }
}
