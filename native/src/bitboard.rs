//! Bitboard line words for the threat solvers (cargo feature `bitboard`, off by default).
//!
//! Every line of the board (19 rows, 19 columns, 37 diagonals, 37 anti-diagonals: 112 "slots") is a `u32` per
//! colour: cell j of the line is bit 4 + j. The four bits before the line and the four after it are "phantom"
//! bits, set in BOTH colours' words for good, so a five-window that leaves the board holds stones of both
//! colours and counts for nothing (exactly as the window tables, which hold only on-board windows).
//!
//! Per slot and colour the position keeps the number of windows holding 3 (resp. 4) of that colour and none of
//! the other (`sc`, packed: low byte 3s, high byte 4s), and per colour the totals of 3-, 4- and 5-windows (`bt`),
//! equal to `kc[p][3]`, `kc[p][4]`, `kc[p][5]`. A stone update reads the 9-cell segment of each of its four lines
//! (8 cells without the centre, both colours: a 16-bit index) and adds the table delta, with no branches and no
//! per-window counters. `Position::make_bb` updates only these (no `cnt`, `kc`, `line`, `near`), and the queries
//! below answer what the continuous-four solver asks from the line words alone:
//!
//! * `bb_n4` / `bb_n3`: any window with 4 (3) of p and none of the other;
//! * `five_cells_bb`: the cells completing a five, in window order (the same list as `five_cells`);
//! * `four_moves_bb`: the cells that make a four (the same set as `threat::four_moves`, in another order);
//! * `line_fresh_bb`: the window part of `move_score` (the same value as `line_fresh`), one table read per line;
//! * `window_counts_bb`: the stones of p and of the other in window w (zone bookkeeping).
//!
//! Feature `capfacts` (A15 change 1, docs/lab/a15-capfacts.md): each `dt` entry also carries the change in each
//! colour's capture patterns on the line and the directions in which the placed stone captures, so the make keeps
//! per-line capture pattern counts (`Position::cc`) and totals (`Position::ct`) as it keeps `sc` / `bt`:
//! `has_capture_bb` and `capture_count_bb` read a total, `capture_slots_bb` compares 128 bytes, and the make gets
//! its capture directions from the entries it loads.
//!
//! Feature `fusedkey` (A15 change 2, docs/lab/a15-change2.md): the `line_fresh` table becomes `lfx`, whose entries
//! also count the capture shapes of `eval::move_score_line` on the line (all within 3 of the centre), so
//! `move_key_bb` gives the whole move score as an exact integer from the four entries `line_fresh_bb` loads, packed
//! with the cell into one i64 key that sorts in the order of the f64 score.

use crate::board::*;
use std::sync::OnceLock;

/// Number of line slots: 19 rows, 19 columns, 37 diagonals (x - y constant), 37 anti-diagonals (x + y constant).
pub const NSLOT: usize = 112;

/// `seendedup`: a set of cells, a bit per padded cell index (as `four_moves_bb`'s seen words): the exact repeat test
/// of the list builders, in place of a linear scan of what they have listed.
#[cfg(feature = "seendedup")]
pub struct CellSet([u64; SIZE.div_ceil(64)]);
#[cfg(feature = "seendedup")]
impl CellSet {
    #[inline(always)]
    pub fn new() -> CellSet {
        CellSet([0; SIZE.div_ceil(64)])
    }
    /// Adds c; true when it was not in the set.
    #[inline(always)]
    pub fn insert(&mut self, c: u16) -> bool {
        let (wi, bi) = (c as usize >> 6, 1u64 << (c & 63));
        let new = self.0[wi] & bi == 0;
        self.0[wi] |= bi;
        new
    }
}
#[cfg(feature = "seendedup")]
impl Default for CellSet {
    fn default() -> CellSet {
        CellSet::new()
    }
}

/// `seendedup`: the linear repeat filter the bitset replaced (first occurrences, in order; debug checks only).
#[cfg(feature = "seendedup")]
pub fn dedup_scan(src: impl IntoIterator<Item = u16>) -> Vec<u16> {
    let mut v: Vec<u16> = Vec::new();
    for c in src {
        if !v.contains(&c) {
            v.push(c);
        }
    }
    v
}

pub struct BbTables {
    /// per cell, per orientation (row, column, diagonal, anti-diagonal): (slot, position j along the line)
    pub geo: Vec<[(u8, u8); 4]>,
    /// per slot: the phantom bits (four before the line and four after it)
    pub off: [u32; NSLOT],
    /// per slot: its orientation k (row, column, diagonal, anti-diagonal); a bit up the line is DIRS8[2 * k]
    pub orient: [u8; NSLOT],
    /// per slot and bit: the cell (u16::MAX for no cell)
    pub slot_cell: Vec<[u16; 32]>,
    /// per slot and start bit: the window id of the five-window starting there (u16::MAX for none)
    pub wid: Vec<[u16; 32]>,
    /// per window id: (slot, start bit)
    pub wslot: Vec<(u8, u8)>,
    /// stone-update deltas by segment index: bits 0-15 the slot delta of the mover's colour (3s + 256 * 4s),
    /// bits 16-31 the same for the other colour, bits 32-47 the mover's new 5-windows. `capfacts`: the 5-windows
    /// in bits 32-39 only (at most 5), then the capture facts (`cap_facts`): bits 40-47 the change in the mover's
    /// capture patterns on the line (i8), bits 48-55 the same for the other colour (i8), bit 56 the mover's stone
    /// captures toward `DIRS8[2k]` (up the line), bit 57 toward `DIRS8[2k + 1]`
    pub dt: Vec<u64>,
    /// `line_fresh` by segment index: the sum over the five windows through the centre of `LINE_F[a][b]`
    #[cfg(not(feature = "fusedkey"))]
    pub lf: Vec<i32>,
    /// `fusedkey`: by segment index, bits 0-31 the `line_fresh` value (i32, as `lf`), bits 32-47 the capture shapes
    /// of `move_score_line` on the line's two directions (`shape_counts`): CAP | THR << 4 | SAVE << 8 | EXP << 12
    #[cfg(feature = "fusedkey")]
    pub lfx: Vec<u64>,
    /// per colour and cell (index p * SIZE + c): what a stone there XORs into the 8 symmetric keys, one cache line
    pub zk: Vec<Zk>,
    /// per cell: the bits of the four slots through it (one bit per slot, as `capture_slots_bb`)
    pub cell_slots: Vec<u128>,
}

/// The 8 key deltas of one stone (`Position::keys[s] ^= z[p][sym[s][c]]`), on one cache line.
#[derive(Clone, Copy, Default)]
#[repr(C, align(64))]
pub struct Zk(pub [u64; 8]);

static BB_TABLES: OnceLock<BbTables> = OnceLock::new();
#[inline(always)]
pub fn bb_tables() -> &'static BbTables {
    BB_TABLES.get_or_init(build)
}

fn build() -> BbTables {
    let n = N as i32;
    let mut geo = vec![[(0u8, 0u8); 4]; SIZE];
    let mut len = [0u32; NSLOT];
    let mut slot_cell = vec![[u16::MAX; 32]; NSLOT];
    for y in 0..n {
        for x in 0..n {
            let c = idx(x as usize, y as usize);
            // row y: j = x; column x: j = y; diagonal x - y = d: j = min(x, y); anti-diagonal x + y = s: j = y - max(0, s - 18)
            let d = x - y;
            let s = x + y;
            let g = [
                (y as usize, x as u32),
                (19 + x as usize, y as u32),
                (38 + (d + n - 1) as usize, x.min(y) as u32),
                (75 + s as usize, (y - (s - (n - 1)).max(0)) as u32),
            ];
            for (k, &(slot, j)) in g.iter().enumerate() {
                geo[c][k] = (slot as u8, j as u8);
                len[slot] = len[slot].max(j + 1);
                slot_cell[slot][(j + 4) as usize] = c as u16;
            }
        }
    }
    let mut off = [0u32; NSLOT];
    for s in 0..NSLOT {
        let l = len[s];
        assert!(l >= 1 && l <= 19);
        off[s] = 0xF | (0xF << (4 + l));
    }
    // windows: the same enumeration as board::build_tables (window ids must agree)
    let t = tables();
    let mut wid = vec![[u16::MAX; 32]; NSLOT];
    let mut wslot = Vec::with_capacity(NWIN);
    for (w, cells) in t.win_cells.iter().enumerate() {
        let c0 = cells[0] as usize;
        let c1 = cells[1] as usize;
        // orientation from the step between the first two cells
        let step = c1 as isize - c0 as isize;
        let k = if step == 1 {
            0
        } else if step == W as isize {
            1
        } else if step == W as isize + 1 {
            2
        } else {
            assert_eq!(step, W as isize - 1);
            3
        };
        let (slot, _) = geo[c0][k];
        let start = cells.iter().map(|&c| geo[c as usize][k].1).min().unwrap() as usize + 4;
        for &c in cells.iter() {
            let j = geo[c as usize][k].1 as usize + 4;
            assert!(j >= start && j < start + 5 && geo[c as usize][k].0 == slot);
        }
        wid[slot as usize][start] = w as u16;
        wslot.push((slot, start as u8));
    }
    let mut dt = vec![0u64; 1 << 16];
    #[cfg(not(feature = "fusedkey"))]
    let mut lf = vec![0i32; 1 << 16];
    #[cfg(feature = "fusedkey")]
    let mut lfx = vec![0u64; 1 << 16];
    for i in 0..(1usize << 16) {
        let (m8, o8) = ((i & 0xFF) as u32, (i >> 8) as u32);
        let m9 = (m8 & 0xF) | ((m8 & 0xF0) << 1);
        let o9 = (o8 & 0xF) | ((o8 & 0xF0) << 1);
        let (mut d3p, mut d4p, mut d5p, mut d3o, mut d4o, mut v) = (0i32, 0i32, 0i32, 0i32, 0i32, 0i32);
        for k in 0..5 {
            let wm = 0x1Fu32 << k;
            let a = (m9 & wm).count_ones() as usize;
            let b = (o9 & wm).count_ones() as usize;
            v += LINE_F[a][b];
            if b == 0 {
                d3p += (a + 1 == 3) as i32 - (a == 3) as i32;
                d4p += (a + 1 == 4) as i32 - (a == 4) as i32;
                d5p += (a + 1 == 5) as i32;
            }
            if a == 0 {
                d3o -= (b == 3) as i32;
                d4o -= (b == 4) as i32;
            }
        }
        let sp = (d3p + 256 * d4p) as u16 as u64;
        let so = (d3o + 256 * d4o) as u16 as u64;
        #[cfg(not(feature = "capfacts"))]
        {
            dt[i] = sp | (so << 16) | ((d5p as u16 as u64) << 32);
        }
        // `capfacts`: every capture pattern a stone at the centre makes or breaks holds the centre, so its four cells
        // lie within 3 of it, inside the segment. Phantom cells (in both words) are neither empty nor stones.
        #[cfg(feature = "capfacts")]
        {
            let ph = m9 & o9;
            let (pr, or) = (m9 & !ph, o9 & !ph);
            let e = !(m9 | o9) & 0x1FF;
            let ctr = 1u32 << 4;
            let pats = |m: u32, o: u32, e: u32| {
                ((e & (o << 1) & (o << 2) & (m << 3)).count_ones() + (e & (o >> 1) & (o >> 2) & (m >> 3)).count_ones()) as i32
            };
            let dcp = pats(pr | ctr, or, e & !ctr) - pats(pr, or, e);
            let dco = pats(or, pr | ctr, e & !ctr) - pats(or, pr, e);
            // the mover's stone captures up the line (the other's at +1, +2, its own at +3) / down (-1, -2, -3)
            let up = (or >> 5) & (or >> 6) & (pr >> 7) & 1;
            let down = (or >> 3) & (or >> 2) & (pr >> 1) & 1;
            debug_assert!((0..=5).contains(&d5p) && (-2..=2).contains(&dcp) && (-2..=1).contains(&dco));
            dt[i] = sp
                | (so << 16)
                | ((d5p as u8 as u64) << 32)
                | ((dcp as i8 as u8 as u64) << 40)
                | ((dco as i8 as u8 as u64) << 48)
                | (((up | (down << 1)) as u64) << 56);
        }
        #[cfg(not(feature = "fusedkey"))]
        {
            lf[i] = v;
        }
        #[cfg(feature = "fusedkey")]
        {
            lfx[i] = (v as u32 as u64) | ((shape_counts(m9, o9) as u64) << 32);
        }
    }
    let mut zk = vec![Zk::default(); 3 * SIZE];
    for p in 1..=2usize {
        for &c in &t.onboard {
            let c = c as usize;
            for s in 0..8 {
                zk[p * SIZE + c].0[s] = t.z[p * SIZE + t.sym[s][c] as usize];
            }
        }
    }
    let mut orient = [0u8; NSLOT];
    for (s, o) in orient.iter_mut().enumerate() {
        *o = if s < 19 { 0 } else if s < 38 { 1 } else if s < 75 { 2 } else { 3 };
    }
    for c in 0..SIZE {
        if !t.on[c] {
            continue;
        }
        for (k, &(slot, j)) in geo[c].iter().enumerate() {
            let up = slot_cell[slot as usize][j as usize + 5];
            assert_eq!(orient[slot as usize] as usize, k);
            assert!(up == u16::MAX || up as isize - c as isize == DIRS8[2 * k]);
        }
    }
    let cell_slots = geo.iter().map(|g| g.iter().fold(0u128, |a, &(slot, _)| a | (1u128 << slot))).collect();
    BbTables {
        geo,
        off,
        orient,
        slot_cell,
        wid,
        wslot,
        dt,
        #[cfg(not(feature = "fusedkey"))]
        lf,
        #[cfg(feature = "fusedkey")]
        lfx,
        zk,
        cell_slots,
    }
}

/// `fusedkey`: the capture shapes of `eval::move_score_line` on one line through an empty centre, for the mover:
/// the 9-cell words of a segment (centre bit 4; phantom cells, off the board, set in both and so none of empty,
/// mover or other, as `OFF` on the board). Per direction (up, then down the line) the same if / else chain:
/// CAP (o o m beyond the centre: the move captures), THR (o o _: a capture threat), SAVE (m m o: the move guards
/// its own pair), EXP (a lone m next to the centre with o and empty on its two sides). Packed CAP | THR << 4 |
/// SAVE << 8 | EXP << 12; each is at most 2 per line, so a sum over four lines stays within its 4 bits.
#[cfg(feature = "fusedkey")]
pub fn shape_counts(m9: u32, o9: u32) -> u32 {
    const E: u32 = 0;
    const M: u32 = 1;
    const O: u32 = 2;
    let cell = |d: i32| {
        let b = (4 + d) as u32;
        ((m9 >> b) & 1) | (((o9 >> b) & 1) << 1)
    };
    let (mut cap, mut thr, mut save, mut exp) = (0u32, 0u32, 0u32, 0u32);
    for s in [1i32, -1] {
        let (b1, b2, b3, bm) = (cell(s), cell(2 * s), cell(3 * s), cell(-s));
        if b1 == O && b2 == O {
            if b3 == M {
                cap += 1;
            } else if b3 == E {
                thr += 1;
            }
        } else if b1 == M && b2 == M {
            if b3 == O {
                save += 1;
            }
        } else if b1 == M && b2 != M && bm != M && ((bm == O && b2 == E) || (bm == E && b2 == O)) {
            exp += 1;
        }
    }
    cap | (thr << 4) | (save << 8) | (exp << 12)
}

/// `fusedkey`: what one CAP shape adds to `move_score_line`, by the mover's captures (`60 + CAPE[k + 1] - CAPE[k]`;
/// at 4 the capture wins: 4,000,000).
#[cfg(feature = "fusedkey")]
pub const CAPV: [i64; 5] = {
    let mut v = [4_000_000i64; 5];
    let mut k = 0;
    while k < 4 {
        v[k] = 60 + (crate::eval::CAPE[k + 1] - crate::eval::CAPE[k]) as i64;
        k += 1;
    }
    v
};
/// `fusedkey`: what one SAVE shape adds, by the other side's captures (`40 + 0.8 * (CAPE[k + 1] - CAPE[k])`, an
/// integer: the CAPE steps are multiples of 5; at 4: 900,000).
#[cfg(feature = "fusedkey")]
pub const SAVEV: [i64; 5] = {
    let mut v = [900_000i64; 5];
    let mut k = 0;
    while k < 4 {
        let d = (crate::eval::CAPE[k + 1] - crate::eval::CAPE[k]) as i64;
        assert!(d % 5 == 0);
        v[k] = 40 + d * 4 / 5;
        k += 1;
    }
    v
};

#[cfg(feature = "fusedkey")]
const _: () = assert!(SIZE <= 1024);
/// `fusedkey`: the cell of a `move_key_bb` key.
#[cfg(feature = "fusedkey")]
#[inline(always)]
pub fn key_cell(k: i64) -> usize {
    1023 - (k & 1023) as usize
}

/// For each start bit s: the three bits of the number of set bits of m among s..s+4.
#[inline(always)]
fn win_counts(m: u32) -> (u32, u32, u32) {
    let (a0, a1, a2, a3, a4) = (m, m >> 1, m >> 2, m >> 3, m >> 4);
    let t = a0 ^ a1;
    let s1 = t ^ a2;
    let c1 = (a0 & a1) | (t & a2);
    let u = a3 ^ a4;
    let c2 = a3 & a4;
    let b0 = s1 ^ u;
    let k0 = s1 & u;
    let v = c1 ^ c2;
    let b1 = v ^ k0;
    let b2 = (c1 & c2) | (v & k0);
    (b0, b1, b2)
}
/// For each start bit s: no set bit of o among s..s+4.
#[inline(always)]
fn free(o: u32) -> u32 {
    !(o | (o >> 1) | (o >> 2) | (o >> 3) | (o >> 4))
}
/// Start bits of the windows holding exactly 3 of m and none of o.
#[inline(always)]
pub fn w3(m: u32, o: u32) -> u32 {
    let (b0, b1, b2) = win_counts(m);
    b0 & b1 & !b2 & free(o)
}
/// Start bits of the windows holding exactly 4 of m and none of o.
#[inline(always)]
pub fn w4(m: u32, o: u32) -> u32 {
    let (b0, b1, b2) = win_counts(m);
    !b0 & !b1 & b2 & free(o)
}

/// Bits of the empty cells where m captures a pair of o along the line, in either direction (m o o x, x o o m);
/// `off` the slot's phantom bits, which hold no stones.
#[inline(always)]
#[cfg_attr(any(feature = "capfacts", all(target_arch = "x86_64", target_feature = "avx2", not(feature = "cap-hint"))), allow(dead_code))]
fn cap_cells(m: u32, o: u32, off: u32) -> u32 {
    let (mr, or) = (m & !off, o & !off);
    let e = !(m | o);
    e & (((or << 1) & (or << 2) & (mr << 3)) | ((or >> 1) & (or >> 2) & (mr >> 3)))
}

/// `capfacts`: the capture facts of a `dt` entry: (change in the mover's capture patterns on the line, the same for
/// the other colour, the mover's capture directions: bit 0 toward `DIRS8[2k]`, bit 1 toward `DIRS8[2k + 1]`).
#[cfg(feature = "capfacts")]
#[inline(always)]
pub fn cap_facts(e: u64) -> (i32, i32, u32) {
    ((e >> 40) as u8 as i8 as i32, (e >> 48) as u8 as i8 as i32, (e >> 56) as u32)
}

/// Segment index of the 8 cells around bit j + 4 (the centre left out) of two line words.
#[inline(always)]
pub fn seg_index(m: u32, o: u32, j: u32) -> usize {
    let sm = m >> j;
    let so = o >> j;
    ((sm & 0xF) | ((sm >> 1) & 0xF0) | ((so & 0xF) << 8) | ((so << 7) & 0xF000)) as usize
}

/// Slots with a nonzero count: (3-windows, 4-windows), one bit per slot.
#[inline]
pub fn nz_slots(sc: &[u16; NSLOT]) -> (u128, u128) {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "bmi2"))]
    unsafe {
        use std::arch::x86_64::*;
        let z = _mm256_setzero_si256();
        let (mut lo, mut hi) = (0u128, 0u128);
        for i in 0..NSLOT / 16 {
            let v = _mm256_loadu_si256(sc.as_ptr().add(16 * i) as *const __m256i);
            let m = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, z)) as u32);
            lo |= (_pext_u32(m, 0x5555_5555) as u128) << (16 * i);
            hi |= (_pext_u32(m, 0xAAAA_AAAA) as u128) << (16 * i);
        }
        (lo, hi)
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2", target_feature = "bmi2")))]
    {
        let (mut lo, mut hi) = (0u128, 0u128);
        for (i, &v) in sc.iter().enumerate() {
            lo |= ((v & 0xFF != 0) as u128) << i;
            hi |= ((v >> 8 != 0) as u128) << i;
        }
        (lo, hi)
    }
}

impl Position {
    /// Whether p has a window with 4 of its stones and none of the other's (`n4(p) > 0`).
    #[inline(always)]
    pub fn bb_n4(&self, p: u8) -> bool {
        self.bt[p as usize][1] > 0
    }
    #[inline(always)]
    pub fn bb_n3(&self, p: u8) -> i32 {
        self.bt[p as usize][0]
    }

    /// `line_fresh` from the line words: one table read per line.
    #[inline]
    pub fn line_fresh_bb(&self, p: u8, c: usize) -> i32 {
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let g = &bt.geo[c];
        let mut v = 0;
        for &(slot, j) in g {
            #[cfg(not(feature = "fusedkey"))]
            {
                v += bt.lf[seg_index(lm[slot as usize], lo[slot as usize], j as u32)];
            }
            #[cfg(feature = "fusedkey")]
            {
                v += bt.lfx[seg_index(lm[slot as usize], lo[slot as usize], j as u32)] as i32;
            }
        }
        v
    }

    /// `fusedkey`: `move_score_line(self, c, p, self.line_fresh_bb(p, c))` as an exact integer s (every term of it is
    /// an integer), packed with the cell: `(s << 10) | (1023 - c)` (SIZE <= 1024). Keys of distinct cells are
    /// distinct, and a descending sort gives s descending, then the cell ascending: the order of the f64 key
    /// `s - c * 1e-6` (scores differ by 1 or more, the cell term stays below 0.000625). c must be empty. Four table
    /// reads (the ones `line_fresh_bb` does), no board reads.
    #[cfg(feature = "fusedkey")]
    #[inline(always)]
    pub fn move_key_bb(&self, p: u8, c: usize) -> i64 {
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let (mut s, mut n) = (0i64, 0u64);
        for &(slot, j) in &bt.geo[c] {
            let e = bt.lfx[seg_index(lm[slot as usize], lo[slot as usize], j as u32)];
            s += e as i32 as i64;
            // 4-bit fields, at most 8 each over the four lines: no carry
            n += e >> 32;
        }
        let (cm, co) = (self.captures[p as usize] as usize, self.captures[3 - p as usize] as usize);
        s += (n & 15) as i64 * CAPV[cm] + ((n >> 4) & 15) as i64 * (18 + 6 * cm as i64) + ((n >> 8) & 15) as i64 * SAVEV[co]
            - ((n >> 12) & 15) as i64 * (25 + 8 * co as i64);
        (s << 10) | (1023 - c as i64)
    }

    /// Stones of p and of the other colour in window w.
    #[inline(always)]
    pub fn window_counts_bb(&self, p: u8, w: usize) -> (u32, u32) {
        let (slot, s) = bb_tables().wslot[w];
        let (slot, s) = (slot as usize, s as u32);
        (((self.lw[p as usize][slot] >> s) & 31).count_ones(), ((self.lw[3 - p as usize][slot] >> s) & 31).count_ones())
    }

    /// `five_cells` from the line words: the same cells in the same order (window order).
    pub fn five_cells_bb(&self, p: u8, out: &mut Vec<u16>) {
        if !self.bb_n4(p) {
            return;
        }
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let (_, mut slots) = nz_slots(&self.sc[p as usize]);
        #[cfg(not(feature = "bb-opt"))]
        let mut found = [(0u16, 0u16); 256];
        // `bb-opt`: not zeroed (a 1 KB memset per call); only the first nf entries are written and read
        #[cfg(feature = "bb-opt")]
        let mut found = [const { std::mem::MaybeUninit::<(u16, u16)>::uninit() }; 256];
        debug_assert!(self.bt[p as usize][1] <= 256);
        let mut nf = 0;
        while slots != 0 {
            let s = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let (m, o) = (lm[s], lo[s]);
            let mut w = w4(m, o);
            let empty = !(m | o);
            while w != 0 {
                let b = w.trailing_zeros();
                w &= w - 1;
                let e = (empty >> b) & 31;
                let cell = bt.slot_cell[s][(b + e.trailing_zeros()) as usize];
                if nf < found.len() {
                    #[cfg(not(feature = "bb-opt"))]
                    {
                        found[nf] = (bt.wid[s][b as usize], cell);
                    }
                    #[cfg(feature = "bb-opt")]
                    found[nf].write((bt.wid[s][b as usize], cell));
                    nf += 1;
                }
            }
        }
        #[cfg(not(feature = "bb-opt"))]
        let f = &mut found[..nf];
        // SAFETY: entries 0..nf were written above
        #[cfg(feature = "bb-opt")]
        let f = unsafe { std::slice::from_raw_parts_mut(found.as_mut_ptr() as *mut (u16, u16), nf) };
        f.sort_unstable();
        // `seendedup`: repeats dropped by a bitset of the cells this call listed (the same list)
        #[cfg(feature = "seendedup")]
        {
            #[cfg(debug_assertions)]
            let start = out.len();
            let mut seen = CellSet::new();
            for &(_, c) in f.iter() {
                if seen.insert(c) {
                    out.push(c);
                }
            }
            #[cfg(debug_assertions)]
            debug_assert_eq!(out[start..], dedup_scan(f.iter().map(|x| x.1))[..], "five_cells_bb");
        }
        #[cfg(not(feature = "seendedup"))]
        {
            let start = out.len();
            for &(_, c) in f.iter() {
                if !out[start..].contains(&c) {
                    out.push(c);
                }
            }
        }
    }

    /// The first cell of `five_cells_bb` (the empty cell of the first window holding four of p), if any.
    #[inline]
    pub fn first_five_cell_bb(&self, p: u8) -> Option<usize> {
        if !self.bb_n4(p) {
            return None;
        }
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let (_, mut slots) = nz_slots(&self.sc[p as usize]);
        let mut best = (u16::MAX, u16::MAX);
        while slots != 0 {
            let s = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let (m, o) = (lm[s], lo[s]);
            let mut w = w4(m, o);
            let empty = !(m | o);
            while w != 0 {
                let b = w.trailing_zeros();
                w &= w - 1;
                let id = bt.wid[s][b as usize];
                if id < best.0 {
                    let e = (empty >> b) & 31;
                    best = (id, bt.slot_cell[s][(b + e.trailing_zeros()) as usize]);
                }
            }
        }
        if best.0 == u16::MAX { None } else { Some(best.1 as usize) }
    }

    /// `capfacts`: slots where p captures, from the make's per-line pattern counts (`Position::cc`): nothing when p
    /// has no capture pattern on the board, else four 32-byte compares (bytes 112-127 are never written).
    #[cfg(feature = "capfacts")]
    #[inline]
    pub fn capture_slots_bb(&self, p: u8) -> u128 {
        if self.ct[p as usize] == 0 {
            return 0;
        }
        let cc = &self.cc[p as usize];
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        // SAFETY: in-bounds unaligned loads of 32 bytes (128 = 4 * 32)
        unsafe {
            use std::arch::x86_64::*;
            let z = _mm256_setzero_si256();
            let mut m = [0u32; 4];
            for (i, mi) in m.iter_mut().enumerate() {
                let v = _mm256_loadu_si256(cc.as_ptr().add(32 * i) as *const __m256i);
                *mi = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(v, z)) as u32);
            }
            (m[0] as u128) | ((m[1] as u128) << 32) | ((m[2] as u128) << 64) | ((m[3] as u128) << 96)
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            let mut nz = 0u128;
            for s in 0..NSLOT {
                nz |= ((cc[s] != 0) as u128) << s;
            }
            nz
        }
    }

    /// `capfacts`: the counters against a recount from the board (tests and debug builds): every capture pattern
    /// (a stone of p, two of the other beyond it, then an empty cell) on its line slot, and the totals.
    #[cfg(feature = "capfacts")]
    pub fn check_capfacts(&self) -> Result<(), String> {
        let bt = bb_tables();
        let b = &self.board;
        let mut cc = [[0u8; 128]; 3];
        let mut ct = [0i32; 3];
        for i in 0..self.n_stones {
            let a = self.stones[i] as usize;
            let p = b[a];
            if p != 1 && p != 2 {
                return Err(format!("stone list entry {i} at {a} holds {p}"));
            }
            let o = 3 - p;
            for (di, d) in DIRS8.into_iter().enumerate() {
                let (a1, a2, a3) = ((a as isize + d) as usize, (a as isize + 2 * d) as usize, (a as isize + 3 * d) as usize);
                if b[a1] == o && b[a2] == o && b[a3] == EMPTY {
                    cc[p as usize][bt.geo[a][di / 2].0 as usize] += 1;
                    ct[p as usize] += 1;
                }
            }
        }
        for p in 1..=2usize {
            if ct[p] != self.ct[p] {
                return Err(format!("ct[{p}] = {} but the board has {}", self.ct[p], ct[p]));
            }
            if let Some(s) = (0..128).find(|&s| cc[p][s] != self.cc[p][s]) {
                return Err(format!("cc[{p}][{s}] = {} but the board has {}", self.cc[p][s], cc[p][s]));
            }
        }
        if self.ct[0] != 0 || self.cc[0].iter().any(|&x| x != 0) {
            return Err("colour 0 counters not zero".into());
        }
        Ok(())
    }

    /// Slots where p captures (`cap_cells` nonzero), one bit per slot: 14 AVX2 steps of 8 slots.
    #[cfg(not(feature = "capfacts"))]
    #[inline]
    pub fn capture_slots_bb(&self, p: u8) -> u128 {
        let off = &bb_tables().off;
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
        // SAFETY: in-bounds unaligned loads of 8 u32 (NSLOT = 14 * 8)
        unsafe {
            use std::arch::x86_64::*;
            let ones = _mm256_set1_epi32(-1);
            let zero = _mm256_setzero_si256();
            let mut nz = 0u128;
            for i in 0..NSLOT / 8 {
                let m = _mm256_loadu_si256(lm.as_ptr().add(8 * i) as *const __m256i);
                let o = _mm256_loadu_si256(lo.as_ptr().add(8 * i) as *const __m256i);
                let f = _mm256_loadu_si256(off.as_ptr().add(8 * i) as *const __m256i);
                let mr = _mm256_andnot_si256(f, m);
                let or = _mm256_andnot_si256(f, o);
                let e = _mm256_andnot_si256(_mm256_or_si256(m, o), ones);
                let fw = _mm256_and_si256(
                    _mm256_and_si256(_mm256_slli_epi32::<1>(or), _mm256_slli_epi32::<2>(or)),
                    _mm256_slli_epi32::<3>(mr),
                );
                let bw = _mm256_and_si256(
                    _mm256_and_si256(_mm256_srli_epi32::<1>(or), _mm256_srli_epi32::<2>(or)),
                    _mm256_srli_epi32::<3>(mr),
                );
                let any = _mm256_and_si256(e, _mm256_or_si256(fw, bw));
                let z = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_cmpeq_epi32(any, zero))) as u32;
                nz |= ((!z & 0xFF) as u128) << (8 * i);
            }
            nz
        }
        #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
        {
            let mut nz = 0u128;
            for s in 0..NSLOT {
                nz |= ((cap_cells(lm[s], lo[s], off[s]) != 0) as u128) << s;
            }
            nz
        }
    }

    /// Whether p can capture now (`find_capture(p).is_some()`), from the line words.
    #[inline]
    pub fn has_capture_bb(&self, p: u8) -> bool {
        #[cfg(feature = "capfacts")]
        return self.ct[p as usize] > 0;
        #[cfg(not(feature = "capfacts"))]
        {
            self.capture_slots_bb(p) != 0
        }
    }

    /// p's captures from the line words, sorted in the board scan's order: (stone list index of the capturing
    /// stone * 8 + direction index in DIRS8, capture cell). Returns how many (at most 64 are kept).
    /// (`seendedup` release builds use `capture_pats_uninit` instead: this and `capture_pats_in` are then unused,
    /// unless `cap-hint`.)
    #[inline]
    #[cfg_attr(all(feature = "seendedup", not(debug_assertions)), allow(dead_code))]
    fn capture_pats_bb(&self, p: u8, out: &mut [(u16, u16); 64]) -> usize {
        self.capture_pats_in(p, self.capture_slots_bb(p), out)
    }

    /// `capture_pats_bb` over the given slots (`capture_slots_bb(p)`, or a mask equal to it).
    #[inline(always)]
    #[cfg_attr(all(feature = "seendedup", not(debug_assertions)), allow(dead_code))]
    fn capture_pats_in(&self, p: u8, slots: u128, out: &mut [(u16, u16); 64]) -> usize {
        // SAFETY: 64 entries to write
        unsafe { self.capture_pats_raw(p, slots, out.as_mut_ptr()) }
    }

    /// `seendedup`: `capture_pats_in` into scratch that is not zeroed; entries 0..n are written (n returned).
    #[cfg(feature = "seendedup")]
    #[inline(always)]
    fn capture_pats_uninit(&self, p: u8, slots: u128, out: &mut [std::mem::MaybeUninit<(u16, u16)>; 64]) -> usize {
        // SAFETY: 64 entries to write; `capture_pats_raw` writes each entry it then reads
        unsafe { self.capture_pats_raw(p, slots, out.as_mut_ptr() as *mut (u16, u16)) }
    }

    /// The body of `capture_pats_in`: writes the patterns at `out[0..n]` (n at most 64, returned), then sorts them.
    /// SAFETY: `out` must be valid for writes of 64 entries; entries past n are neither written nor read.
    #[inline(always)]
    unsafe fn capture_pats_raw(&self, p: u8, mut slots: u128, out: *mut (u16, u16)) -> usize {
        const CAP: usize = 64;
        if slots == 0 {
            return 0;
        }
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let mut n = 0;
        while slots != 0 {
            let s = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let k = bt.orient[s] as u16;
            let (mr, or) = (lm[s] & !bt.off[s], lo[s] & !bt.off[s]);
            let e = !(lm[s] | lo[s]);
            let sc = &bt.slot_cell[s];
            // m o o x: the stone three bits below, direction +step (index 2k); x o o m: three above (2k + 1)
            let mut fw = e & (or << 1) & (or << 2) & (mr << 3);
            while fw != 0 {
                let x = fw.trailing_zeros() as usize;
                fw &= fw - 1;
                if n < CAP {
                    // SAFETY: n < 64 (the caller's room)
                    unsafe { out.add(n).write((self.stone_at[sc[x - 3] as usize] as u16 * 8 + 2 * k, sc[x])) };
                    n += 1;
                }
            }
            let mut bw = e & (or >> 1) & (or >> 2) & (mr >> 3);
            while bw != 0 {
                let x = bw.trailing_zeros() as usize;
                bw &= bw - 1;
                if n < CAP {
                    // SAFETY: n < 64 (the caller's room)
                    unsafe { out.add(n).write((self.stone_at[sc[x + 3] as usize] as u16 * 8 + 2 * k + 1, sc[x])) };
                    n += 1;
                }
            }
        }
        // SAFETY: entries 0..n were written above
        let v = unsafe { std::slice::from_raw_parts_mut(out, n) };
        // insertion sort (a handful of entries)
        for i in 1..v.len() {
            let mut j = i;
            while j > 0 && v[j - 1].0 > v[j].0 {
                v.swap(j - 1, j);
                j -= 1;
            }
        }
        n
    }

    /// `capture_moves` from the line words: the same cells in the same order.
    pub fn capture_moves_bb(&self, p: u8, out: &mut Vec<u16>) {
        // `seendedup`: scratch not zeroed, repeats dropped by a bitset of the cells this call listed (the same list)
        #[cfg(feature = "seendedup")]
        {
            let mut pats = [const { std::mem::MaybeUninit::<(u16, u16)>::uninit() }; 64];
            let n = self.capture_pats_uninit(p, self.capture_slots_bb(p), &mut pats);
            // SAFETY: entries 0..n were written
            let v = unsafe { std::slice::from_raw_parts(pats.as_ptr() as *const (u16, u16), n) };
            #[cfg(debug_assertions)]
            let start = out.len();
            let mut seen = CellSet::new();
            for &(_, c) in v {
                if seen.insert(c) {
                    out.push(c);
                }
            }
            #[cfg(debug_assertions)]
            {
                let mut old = [(0u16, 0u16); 64];
                let m = self.capture_pats_bb(p, &mut old);
                debug_assert_eq!(out[start..], dedup_scan(old[..m].iter().map(|x| x.1))[..], "capture_moves_bb");
            }
        }
        #[cfg(not(feature = "seendedup"))]
        {
            let mut pats = [(0u16, 0u16); 64];
            let n = self.capture_pats_bb(p, &mut pats);
            let start = out.len();
            for &(_, c) in &pats[..n] {
                if !out[start..].contains(&c) {
                    out.push(c);
                }
            }
        }
    }

    /// `cap-hint` (A16): `capture_moves_bb(p, out)` given `before`, p's capture slots (`capture_slots_bb(p)`) in the
    /// position before the last move, when that move was a stone of the other colour at c that captured nothing.
    /// Such a move changes the line words of the four lines through c only, so only their bits are recomputed (four
    /// scalar tests instead of the 14-step scan of all 112 slots); the slot set, and so the list, is the same.
    #[cfg(feature = "cap-hint")]
    #[inline]
    pub fn capture_moves_after_bb(&self, p: u8, before: u128, c: usize, out: &mut Vec<u16>) {
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        // the four slots' bits cleared at once (a table read; variable u128 shifts are several instructions each),
        // then set again where a capture is (rare: a branch)
        let mut slots = before & !bt.cell_slots[c];
        for &(slot, _) in &bt.geo[c] {
            let s = slot as usize;
            if cap_cells(lm[s], lo[s], bt.off[s]) != 0 {
                slots |= 1u128 << s;
            }
        }
        debug_assert_eq!(slots, self.capture_slots_bb(p), "capture_moves_after_bb at {c}");
        let mut pats = [(0u16, 0u16); 64];
        let n = self.capture_pats_in(p, slots, &mut pats);
        let start = out.len();
        for &(_, c) in &pats[..n] {
            if !out[start..].contains(&c) {
                out.push(c);
            }
        }
    }

    /// `find_capture` from the line words: the same cell.
    #[inline]
    pub fn find_capture_bb(&self, p: u8) -> Option<usize> {
        // `seendedup`: scratch not zeroed
        #[cfg(feature = "seendedup")]
        {
            let mut pats = [const { std::mem::MaybeUninit::<(u16, u16)>::uninit() }; 64];
            let n = self.capture_pats_uninit(p, self.capture_slots_bb(p), &mut pats);
            // SAFETY: entry 0 was written when n > 0
            if n == 0 { None } else { Some(unsafe { pats[0].assume_init() }.1 as usize) }
        }
        #[cfg(not(feature = "seendedup"))]
        {
            let mut pats = [(0u16, 0u16); 64];
            let n = self.capture_pats_bb(p, &mut pats);
            if n == 0 { None } else { Some(pats[0].1 as usize) }
        }
    }

    /// `capture_threats` (the number of capture patterns): `capfacts`, the make's total.
    #[cfg(feature = "capfacts")]
    #[inline]
    pub fn capture_count_bb(&self, p: u8) -> i32 {
        self.ct[p as usize]
    }
    /// `capture_threats` (the number of capture patterns) from the line words.
    #[cfg(not(feature = "capfacts"))]
    #[inline]
    pub fn capture_count_bb(&self, p: u8) -> i32 {
        let mut slots = self.capture_slots_bb(p);
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let mut n = 0;
        while slots != 0 {
            let s = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let (mr, or) = (lm[s] & !bt.off[s], lo[s] & !bt.off[s]);
            let e = !(lm[s] | lo[s]);
            n += (e & (or << 1) & (or << 2) & (mr << 3)).count_ones() + (e & (or >> 1) & (or >> 2) & (mr >> 3)).count_ones();
        }
        n as i32
    }

    /// Cells where p makes a four (an empty cell of a window holding 3 of p and none of the other), appended
    /// without repeats: the set of `threat::four_moves`, in slot order.
    pub fn four_moves_bb(&self, p: u8, out: &mut Vec<u16>) {
        if self.bb_n3(p) == 0 {
            return;
        }
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let (mut slots, _) = nz_slots(&self.sc[p as usize]);
        // cells this call listed: a bit per padded cell index
        let mut seen = [0u64; SIZE.div_ceil(64)];
        while slots != 0 {
            let s = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let (m, o) = (lm[s], lo[s]);
            let w = w3(m, o);
            let mut cells = (w | (w << 1) | (w << 2) | (w << 3) | (w << 4)) & !(m | o);
            while cells != 0 {
                let b = cells.trailing_zeros() as usize;
                cells &= cells - 1;
                let c = bt.slot_cell[s][b];
                let (wi, bi) = (c as usize >> 6, 1u64 << (c & 63));
                if seen[wi] & bi == 0 {
                    seen[wi] |= bi;
                    out.push(c);
                }
            }
        }
    }

    /// `vleaf`: whether a stone of p at the empty cell c would capture (`capfacts`: lines without a capture
    /// pattern of p are skipped, and nothing is read when p has none on the board).
    #[cfg(feature = "vleaf")]
    #[inline(always)]
    pub fn captures_at_bb(&self, p: u8, c: usize) -> bool {
        if self.ct[p as usize] == 0 {
            return false;
        }
        let bt = bb_tables();
        let (pi, oi) = (p as usize, 3 - p as usize);
        for &(slot, j) in &bt.geo[c] {
            let s = slot as usize;
            if self.cc[pi][s] == 0 {
                continue;
            }
            // phantom bits (off the board) hold no stones here; c is bit j + 4 (as `Position::capture_dirs`)
            let off = bt.off[s];
            let (m, o) = (self.lw[pi][s] & !off, self.lw[oi][s] & !off);
            let j = j as u32;
            let up = (o >> (j + 5)) & (o >> (j + 6)) & (m >> (j + 7));
            let down = (o >> (j + 3)) & (o >> (j + 2)) & (m >> (j + 1));
            if (up | down) & 1 != 0 {
                return true;
            }
        }
        false
    }

    /// `vleaf`: whether a stone of p at the empty cell c would complete a window holding 4 of p and none of the
    /// other (the windows through c).
    #[cfg(feature = "vleaf")]
    #[inline(always)]
    pub fn makes_four_bb(&self, p: u8, c: usize) -> bool {
        let bt = bb_tables();
        let (lm, lo) = (&self.lw[p as usize], &self.lw[3 - p as usize]);
        let mut any = 0;
        for &(slot, j) in &bt.geo[c] {
            let s = slot as usize;
            let j = j as u32;
            // the windows through bit j + 4 start at bits j..=j + 4
            any |= w4(lm[s] | (1 << (j + 4)), lo[s]) & (0x1F << j);
        }
        any != 0
    }
}
