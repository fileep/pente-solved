//! Rules, geometry tables and the incrementally maintained position.
//!
//! Cell numbering, windows, symmetries and Zobrist keys are exactly those of `js/engine.js`, so moves, canonical
//! keys and book entries pass unchanged between the browser engine and this one (tests check this).

use std::sync::OnceLock;

pub const N: usize = 19;
pub const PAD: usize = 3;
pub const W: usize = N + 2 * PAD;
pub const SIZE: usize = W * W;
pub const EMPTY: u8 = 0;
pub const OFF: u8 = 3;
pub const MID: usize = (N - 1) / 2;
pub const NWIN: usize = 1020;
pub const CENTER: usize = idx(MID, MID);
pub const DIRS8: [isize; 8] = [1, -1, W as isize, -(W as isize), W as isize + 1, -(W as isize) - 1, W as isize - 1, -(W as isize) + 1];
pub const DIRS4: [isize; 4] = [1, W as isize, W as isize + 1, W as isize - 1];
pub const MAXMOVES: usize = 400;

pub const fn idx(x: usize, y: usize) -> usize {
    (y + PAD) * W + (x + PAD)
}
pub fn col_of(i: usize) -> i32 {
    (i % W) as i32 - PAD as i32
}
pub fn row_of(i: usize) -> i32 {
    (i / W) as i32 - PAD as i32
}
pub fn cheb(a: usize, b: usize) -> i32 {
    (col_of(a) - col_of(b)).abs().max((row_of(a) - row_of(b)).abs())
}

const COLS: &[u8] = b"ABCDEFGHJKLMNOPQRST";
pub fn cell_name(c: usize) -> String {
    format!("{}{}", COLS[col_of(c) as usize] as char, N as i32 - row_of(c))
}
pub fn parse_cell(s: &str) -> Option<usize> {
    let s = s.trim().to_ascii_uppercase();
    let b = s.as_bytes();
    if b.is_empty() {
        return None;
    }
    let x = COLS.iter().position(|&c| c == b[0])?;
    let r: i32 = s[1..].parse().ok()?;
    let y = N as i32 - r;
    if !(0..N as i32).contains(&y) {
        return None;
    }
    Some(idx(x, y as usize))
}

/// LINE_F[a][o]: what a window holding a of my stones and o of theirs adds to the value of my playing one of its
/// cells (engine.js moveScore, window part).
pub const LINE_F: [[i32; 6]; 6] = {
    const WV: [i32; 6] = [0, 1, 7, 45, 420, 0];
    let mut f = [[0i32; 6]; 6];
    let mut a = 0;
    while a < 6 {
        let mut o = 0;
        while o < 6 {
            let mut s = 0;
            if o == 0 && a < 5 {
                s += if a == 4 { 4_000_000 } else { WV[a + 1] - WV[a] };
            }
            if a == 0 && o < 5 {
                s += if o == 4 { 1_000_000 } else if o == 3 { 70 } else { WV[o] };
            }
            f[a][o] = s;
            o += 1;
        }
        a += 1;
    }
    f
};

pub struct Tables {
    pub on: [bool; SIZE],
    pub onboard: Vec<u16>,
    pub win_cells: Vec<[u16; 5]>,
    pub cw_start: Vec<u32>,
    pub cell_wins: Vec<u16>,
    pub sym: Vec<[u16; SIZE]>,
    pub sym_inv: [usize; 8],
    pub z: Vec<u64>,
    pub zcap: [u64; 24],
    pub zside: u64,
    pub cheb_center: [u8; SIZE],
}

/// Bit k set when window k of the chunk holds four of mine and none of theirs (branch-free, so it vectorizes).
#[inline(always)]
fn four_mask<const K: usize>(mine: &[u8; K], theirs: &[u8; K]) -> u32 {
    let mut m = 0u32;
    for k in 0..K {
        m |= (((mine[k] == 4) & (theirs[k] == 0)) as u32) << k;
    }
    m
}

static TABLES: OnceLock<Tables> = OnceLock::new();
pub fn tables() -> &'static Tables {
    TABLES.get_or_init(build_tables)
}

fn build_tables() -> Tables {
    let mut on = [false; SIZE];
    let mut onboard = Vec::with_capacity(N * N);
    for y in 0..N {
        for x in 0..N {
            on[idx(x, y)] = true;
            onboard.push(idx(x, y) as u16);
        }
    }
    let mut win_cells = Vec::with_capacity(NWIN);
    for y in 0..N as i32 {
        for x in 0..N as i32 {
            for (dx, dy) in [(1, 0), (0, 1), (1, 1), (-1, 1)] {
                let (ex, ey) = (x + 4 * dx, y + 4 * dy);
                if ex < 0 || ex >= N as i32 || ey < 0 || ey >= N as i32 {
                    continue;
                }
                let mut c = [0u16; 5];
                for k in 0..5 {
                    c[k as usize] = idx((x + k * dx) as usize, (y + k * dy) as usize) as u16;
                }
                win_cells.push(c);
            }
        }
    }
    assert_eq!(win_cells.len(), NWIN);
    let mut per: Vec<Vec<u16>> = vec![Vec::new(); SIZE];
    for (w, c) in win_cells.iter().enumerate() {
        for &cell in c {
            per[cell as usize].push(w as u16);
        }
    }
    let mut cw_start = Vec::with_capacity(SIZE + 1);
    let mut cell_wins = Vec::new();
    for p in &per {
        cw_start.push(cell_wins.len() as u32);
        cell_wins.extend_from_slice(p);
    }
    cw_start.push(cell_wins.len() as u32);

    let mut sym = vec![[u16::MAX; SIZE]; 8];
    for s in 0..8 {
        for &c in &onboard {
            let c = c as usize;
            let (mut u, mut v) = (col_of(c) - MID as i32, row_of(c) - MID as i32);
            if s & 4 != 0 {
                u = -u;
            }
            for _ in 0..(s & 3) {
                let t = u;
                u = -v;
                v = t;
            }
            sym[s][c] = idx((u + MID as i32) as usize, (v + MID as i32) as usize) as u16;
        }
    }
    let mut sym_inv = [0usize; 8];
    for s in 0..8 {
        for t in 0..8 {
            if onboard.iter().all(|&c| sym[t][sym[s][c as usize] as usize] == c) {
                sym_inv[s] = t;
                break;
            }
        }
    }
    // splitmix64 from a fixed seed, the same stream as engine.js (keys must be linearly independent: an earlier
    // 32-bit xorshift stream put every key in a 32-dimensional space, so unrelated positions collided)
    let mut seed: u64 = 0x9e37_79b9;
    let mut rnd = || {
        seed = seed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = seed;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    };
    let z: Vec<u64> = (0..3 * SIZE).map(|_| rnd()).collect();
    let mut zcap = [0u64; 24];
    for zc in zcap.iter_mut() {
        *zc = rnd();
    }
    let zside = rnd();
    let mut cheb_center = [0u8; SIZE];
    for &c in &onboard {
        cheb_center[c as usize] = cheb(c as usize, CENTER) as u8;
    }
    Tables { on, onboard, win_cells, cw_start, cell_wins, sym, sym_inv, z, zcap, zside, cheb_center }
}

/// The 8 symmetric Zobrist keys of a position (`Position::keys`). `keys64`: one 64-byte aligned block, so each half
/// of a key update (two 32-byte XORs) stays within one cache line; indexing, `iter`, comparisons and copies work as
/// on the plain array.
#[cfg(feature = "keys64")]
#[repr(align(64))]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Keys(pub [u64; 8]);
#[cfg(not(feature = "keys64"))]
pub type Keys = [u64; 8];
#[cfg(feature = "keys64")]
impl std::ops::Deref for Keys {
    type Target = [u64; 8];
    #[inline(always)]
    fn deref(&self) -> &[u64; 8] {
        &self.0
    }
}
#[cfg(feature = "keys64")]
impl std::ops::DerefMut for Keys {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [u64; 8] {
        &mut self.0
    }
}
#[cfg(feature = "keys64")]
impl PartialEq<[u64; 8]> for Keys {
    fn eq(&self, o: &[u64; 8]) -> bool {
        self.0 == *o
    }
}
#[cfg(feature = "keys64")]
impl PartialEq<Keys> for [u64; 8] {
    fn eq(&self, o: &Keys) -> bool {
        *self == o.0
    }
}

/// `snapundo` in release builds: an undo skips the key, `bt` and `ct` updates (the make's snapshot restores them).
/// Debug builds still do them and compare them with the snapshot after every undo.
const SNAP_SKIP: bool = cfg!(all(feature = "snapundo", not(debug_assertions)));

/// A position with incremental window counts, three proximity maps and the 8 symmetric Zobrist keys.
#[derive(Clone)]
pub struct Position {
    pub tournament: bool,
    pub board: [u8; SIZE],
    /// stones of each colour (index 1, 2) in each window
    pub cnt: [[u8; NWIN]; 3],
    /// kc[p][k]: windows holding k stones of p and none of the other colour
    pub kc: [[i32; 6]; 3],
    /// near[r-1][c] > 0 when a stone is within Chebyshev distance r of c (r = 1, 2, 3)
    pub near: [[u8; SIZE]; 3],
    pub stones: [u16; MAXMOVES],
    pub stone_at: [i16; SIZE],
    pub n_stones: usize,
    pub captures: [u8; 3],
    pub to_move: u8,
    pub move_count: usize,
    pub winner: u8,
    /// 1 five, 2 captures
    pub win_reason: u8,
    pub keys: Keys,
    /// line[p][c]: the window part of `move_score` for p playing c, kept up to date incrementally (`noline`: gone;
    /// `move_score` reads the line words instead, `line_fresh` the window counts)
    #[cfg(not(feature = "noline"))]
    pub line: [[i32; SIZE]; 3],
    pub hist: [u16; 512],
    cap_stack: Vec<u16>,
    cap_count: [u8; 512],
    /// `bb-opt`: the line-word table entries (`bitboard::BbTables::dt`) of every stone update the makes did, four
    /// per update, in order: an undo takes its updates' entries from here instead of looking them up again (its
    /// updates are the makes' in reverse order, each with the same eight neighbouring cells on its lines).
    /// `snapundo`: each make first pushes 3 more entries, its snapshot (`snap_push`): the keys, `bt` and `ct` as
    /// they were before it, which its undo pops last and restores (`snap_pop`)
    #[cfg(feature = "bb-opt")]
    dts: Vec<[u64; 4]>,
    /// line words per colour (index 1, 2), see `bitboard`
    #[cfg(feature = "bitboard")]
    pub lw: [[u32; crate::bitboard::NSLOT]; 3],
    /// per colour and slot: windows holding 3 (low byte) and 4 (high byte) of that colour and none of the other
    #[cfg(feature = "bitboard")]
    pub sc: [[u16; crate::bitboard::NSLOT]; 3],
    /// per colour: windows holding 3, 4, 5 of that colour and none of the other (`kc[p][3..=5]`)
    #[cfg(feature = "bitboard")]
    pub bt: [[i32; 3]; 3],
    /// `capfacts`: per colour and slot, the capture patterns of that colour on the line (an empty cell, two stones
    /// of the other colour beyond it, then one of its own; one per cell and direction); 112 slots used, padded to
    /// 4 x 32 bytes for `capture_slots_bb`
    #[cfg(feature = "capfacts")]
    pub cc: [[u8; 128]; 3],
    /// `capfacts`: per colour, the capture patterns on the board (`capture_count_bb`, the sum of `cc`)
    #[cfg(feature = "capfacts")]
    pub ct: [i32; 3],
    /// debug builds: moves made by `make_light` and not yet undone (a full make or undo must not mix with them)
    #[cfg(debug_assertions)]
    light_depth: u32,
}

impl Position {
    pub fn new(tournament: bool) -> Position {
        let t = tables();
        let mut board = [OFF; SIZE];
        for &c in &t.onboard {
            board[c as usize] = EMPTY;
        }
        let mut kc = [[0i32; 6]; 3];
        kc[1][0] = NWIN as i32;
        kc[2][0] = NWIN as i32;
        Position {
            tournament,
            board,
            cnt: [[0; NWIN]; 3],
            kc,
            near: [[0; SIZE]; 3],
            stones: [0; MAXMOVES],
            stone_at: [-1; SIZE],
            n_stones: 0,
            captures: [0; 3],
            to_move: 1,
            move_count: 0,
            winner: 0,
            win_reason: 0,
            keys: Keys::default(),
            #[cfg(not(feature = "noline"))]
            line: {
                let mut l = [[0i32; SIZE]; 3];
                for c in 0..SIZE {
                    let n = (t.cw_start[c + 1] - t.cw_start[c]) as i32;
                    l[1][c] = n * LINE_F[0][0];
                    l[2][c] = n * LINE_F[0][0];
                }
                l
            },
            hist: [0; 512],
            cap_stack: Vec::with_capacity(256),
            cap_count: [0; 512],
            #[cfg(feature = "bb-opt")]
            dts: Vec::with_capacity(64),
            #[cfg(feature = "bitboard")]
            lw: {
                let off = &crate::bitboard::bb_tables().off;
                [[0; crate::bitboard::NSLOT], *off, *off]
            },
            #[cfg(feature = "bitboard")]
            sc: [[0; crate::bitboard::NSLOT]; 3],
            #[cfg(feature = "bitboard")]
            bt: [[0; 3]; 3],
            #[cfg(feature = "capfacts")]
            cc: [[0; 128]; 3],
            #[cfg(feature = "capfacts")]
            ct: [0; 3],
            #[cfg(debug_assertions)]
            light_depth: 0,
        }
    }

    pub fn from_moves(moves: &[usize], tournament: bool) -> Result<Position, String> {
        let mut p = Position::new(tournament);
        for &m in moves {
            if let Some(why) = p.why_illegal(m) {
                return Err(format!("illegal move {} ({why})", if m < SIZE { cell_name(m) } else { m.to_string() }));
            }
            p.make(m);
        }
        Ok(p)
    }

    pub fn moves(&self) -> Vec<usize> {
        self.hist[..self.move_count].iter().map(|&m| m as usize).collect()
    }

    #[inline(always)]
    pub fn n3(&self, p: u8) -> i32 {
        self.kc[p as usize][3]
    }
    #[inline(always)]
    pub fn n4(&self, p: u8) -> i32 {
        self.kc[p as usize][4]
    }

    /// Places (`add`) or removes a stone of p at c. FULL: also the line scores and the proximity maps; without it
    /// (`make_light`) only the window counts, kc, keys, the board and the stone list, which is all the threat
    /// solvers read. Returns `bb_update`'s capture directions (0 without `capfacts`).
    #[inline(always)]
    fn set_stone<const FULL: bool, const INV: bool>(&mut self, c: usize, p: u8, add: bool) -> u32 {
        let t = tables();
        let o = 3 - p;
        let (pi, oi) = (p as usize, o as usize);
        let (s, e) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        for &w in &t.cell_wins[s..e] {
            let w = w as usize;
            let a = self.cnt[pi][w] as usize;
            let b = self.cnt[oi][w] as usize;
            #[cfg(not(feature = "noline"))]
            if FULL {
                let a2 = if add { a + 1 } else { a - 1 };
                let dp = LINE_F[a2][b] - LINE_F[a][b];
                let dq = LINE_F[b][a2] - LINE_F[b][a];
                for &x in &t.win_cells[w] {
                    self.line[pi][x as usize] += dp;
                    self.line[oi][x as usize] += dq;
                }
            }
            if add {
                if b == 0 {
                    self.kc[pi][a] -= 1;
                    self.kc[pi][a + 1] += 1;
                }
                if a == 0 {
                    self.kc[oi][b] -= 1;
                }
                self.cnt[pi][w] = (a + 1) as u8;
            } else {
                if b == 0 {
                    self.kc[pi][a] -= 1;
                    self.kc[pi][a - 1] += 1;
                }
                if a == 1 {
                    self.kc[oi][b] += 1;
                }
                self.cnt[pi][w] = (a - 1) as u8;
            }
        }
        #[cfg(feature = "bitboard")]
        let dirs = {
            let d = self.bb_update::<INV>(c, p, add);
            if !(INV && SNAP_SKIP) {
                self.bb_keys(c, p);
            }
            d
        };
        #[cfg(not(feature = "bitboard"))]
        let dirs = 0u32;
        #[cfg(not(feature = "bitboard"))]
        {
            let base = pi * SIZE;
            for s in 0..8 {
                self.keys[s] ^= t.z[base + t.sym[s][c] as usize];
            }
        }
        let ci = c as isize;
        let wi = W as isize;
        #[cfg(feature = "bitboard")]
        if FULL {
            self.near_swar(c, add);
        }
        if add {
            if FULL && !cfg!(feature = "bitboard") {
                for r in 1..=3isize {
                    let nr = &mut self.near[(r - 1) as usize];
                    for dy in -r..=r {
                        let row = ci + dy * wi;
                        for dx in -r..=r {
                            let q = row + dx;
                            if q >= 0 && (q as usize) < SIZE {
                                nr[q as usize] += 1;
                            }
                        }
                    }
                }
            }
            self.board[c] = p;
            self.stone_at[c] = self.n_stones as i16;
            self.stones[self.n_stones] = c as u16;
            self.n_stones += 1;
        } else {
            if FULL && !cfg!(feature = "bitboard") {
                for r in 1..=3isize {
                    let nr = &mut self.near[(r - 1) as usize];
                    for dy in -r..=r {
                        let row = ci + dy * wi;
                        for dx in -r..=r {
                            let q = row + dx;
                            if q >= 0 && (q as usize) < SIZE {
                                nr[q as usize] -= 1;
                            }
                        }
                    }
                }
            }
            self.board[c] = EMPTY;
            let i = self.stone_at[c] as usize;
            self.n_stones -= 1;
            let last = self.stones[self.n_stones];
            self.stones[i] = last;
            self.stone_at[last as usize] = i as i16;
            self.stone_at[c] = -1;
        }
        dirs
    }

    #[inline(always)]
    fn cap_key(&mut self, p: u8, k: u8) {
        // a finished game can be played on by null-move probes; counts past 7 share the last key
        let z = tables().zcap[p as usize * 8 + (k as usize).min(7)];
        for s in 0..8 {
            self.keys[s] ^= z;
        }
    }
    #[inline(always)]
    fn side_key(&mut self) {
        let z = tables().zside;
        for s in 0..8 {
            self.keys[s] ^= z;
        }
    }

    pub fn why_illegal(&self, c: usize) -> Option<&'static str> {
        if self.winner != 0 {
            return Some("game over");
        }
        if c >= SIZE || !tables().on[c] {
            return Some("off board");
        }
        if self.board[c] != EMPTY {
            return Some("occupied");
        }
        if self.move_count == 0 && c != CENTER {
            return Some("first move must be the centre point");
        }
        if self.tournament && self.move_count == 2 && tables().cheb_center[c] < 3 {
            return Some("tournament rule");
        }
        None
    }
    #[inline]
    pub fn is_legal(&self, c: usize) -> bool {
        self.why_illegal(c).is_none()
    }
    pub fn legal_moves(&self) -> Vec<usize> {
        tables().onboard.iter().map(|&c| c as usize).filter(|&c| self.is_legal(c)).collect()
    }

    /// Make a move without legality checks.
    pub fn make(&mut self, c: usize) {
        #[cfg(debug_assertions)]
        debug_assert!(self.light_depth == 0, "full make on top of {} light moves (line and near are stale)", self.light_depth);
        self.make_impl::<true>(c);
    }

    /// Undo the last move (made by `make`).
    pub fn undo(&mut self) {
        #[cfg(debug_assertions)]
        debug_assert!(self.light_depth == 0, "full undo of a light move: pair make_light with undo_light");
        self.undo_impl::<true>();
    }

    /// `make` without the line scores (`line`) and the proximity maps (`near`): they are left as they were, stale,
    /// until the matching `undo_light`. Everything else (window counts, kc, keys, board, stone list, captures,
    /// history, winner, side to move) is updated exactly as `make` does it, in the same order, so the stone list
    /// comes out the same. For the threat solvers, which read none of `line` and `near` (`line_fresh` gives the
    /// line score). Every `make_light` must be undone by `undo_light`, with no full `make` or `undo` between them.
    pub fn make_light(&mut self, c: usize) {
        #[cfg(debug_assertions)]
        {
            self.light_depth += 1;
        }
        self.make_impl::<false>(c);
    }

    /// Undo the last move, made by `make_light`.
    pub fn undo_light(&mut self) {
        #[cfg(debug_assertions)]
        {
            debug_assert!(self.light_depth > 0 || self.move_count == 0, "undo_light of a move made by a full make");
            self.light_depth = self.light_depth.saturating_sub(1);
        }
        self.undo_impl::<false>();
    }

    /// `line[p][c]` computed from the window counts: the sum of `LINE_F[cnt[p][w]][cnt[3 - p][w]]` over the
    /// windows w through c (0 off the board). Equal to `line[p][c]` whenever no light move is outstanding; the
    /// threat solvers use it under `make_light`.
    #[inline]
    pub fn line_fresh(&self, p: u8, c: usize) -> i32 {
        let t = tables();
        let (mine, theirs) = (&self.cnt[p as usize], &self.cnt[3 - p as usize]);
        let (s, e) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
        let mut v = 0i32;
        for &w in &t.cell_wins[s..e] {
            let w = w as usize;
            v += LINE_F[mine[w] as usize][theirs[w] as usize];
        }
        v
    }

    #[inline(always)]
    fn make_impl<const FULL: bool>(&mut self, c: usize) {
        self.make_gen::<FULL, false>(c)
    }

    /// The make of `make_impl`; BB: only the line words (`set_stone_bb`), not the window counts.
    #[inline(always)]
    fn make_gen<const FULL: bool, const BB: bool>(&mut self, c: usize) {
        let p = self.to_move;
        let o = 3 - p;
        // `snapundo`: the keys, `bt` and `ct` before anything changes
        #[cfg(feature = "snapundo")]
        self.snap_push();
        self.hist[self.move_count] = c as u16;
        // `capfacts`: the put returns the directions in which the stone captures (from the table entries it loads)
        #[cfg(feature = "capfacts")]
        let caps = self.put::<FULL, BB, false>(c, p, true);
        #[cfg(not(feature = "capfacts"))]
        self.put::<FULL, BB, false>(c, p, true);
        let mut ncap = 0u8;
        // `bb-opt`: the capture test from the line words, all eight directions at once, then the captures in the
        // order of DIRS8 as below
        #[cfg(feature = "bb-opt")]
        {
            #[cfg(not(feature = "capfacts"))]
            let caps = self.capture_dirs(c, p);
            let mut caps = caps;
            debug_assert_eq!(caps, self.capture_dirs_board(c, p), "capture_dirs at {c}");
            while caps != 0 {
                let d = DIRS8[caps.trailing_zeros() as usize];
                caps &= caps - 1;
                let c1 = (c as isize + d) as usize;
                let c2 = (c as isize + 2 * d) as usize;
                self.put::<FULL, BB, false>(c1, o, false);
                self.put::<FULL, BB, false>(c2, o, false);
                self.cap_stack.push(c1 as u16);
                self.cap_stack.push(c2 as u16);
                let k = self.captures[p as usize];
                self.cap_key(p, k);
                self.captures[p as usize] += 1;
                self.cap_key(p, k + 1);
                ncap += 2;
            }
        }
        #[cfg(not(feature = "bb-opt"))]
        for d in DIRS8 {
            let c1 = (c as isize + d) as usize;
            let c2 = (c as isize + 2 * d) as usize;
            let c3 = (c as isize + 3 * d) as usize;
            if self.board[c1] == o && self.board[c2] == o && self.board[c3] == p {
                self.put::<FULL, BB, false>(c1, o, false);
                self.put::<FULL, BB, false>(c2, o, false);
                self.cap_stack.push(c1 as u16);
                self.cap_stack.push(c2 as u16);
                let k = self.captures[p as usize];
                self.cap_key(p, k);
                self.captures[p as usize] += 1;
                self.cap_key(p, k + 1);
                ncap += 2;
            }
        }
        self.cap_count[self.move_count] = ncap;
        #[cfg(feature = "bitboard")]
        let five = self.bt[p as usize][2] > 0;
        #[cfg(not(feature = "bitboard"))]
        let five = self.kc[p as usize][5] > 0;
        if five {
            self.winner = p;
            self.win_reason = 1;
        } else if self.captures[p as usize] >= 5 {
            self.winner = p;
            self.win_reason = 2;
        }
        self.to_move = o;
        self.side_key();
        self.move_count += 1;
        #[cfg(all(feature = "capfacts", debug_assertions))]
        if let Err(e) = self.check_capfacts() {
            panic!("capfacts after the make of {}: {e}", cell_name(c));
        }
    }

    #[inline(always)]
    fn undo_impl<const FULL: bool>(&mut self) {
        self.undo_gen::<FULL, false>()
    }

    #[inline(always)]
    fn undo_gen<const FULL: bool, const BB: bool>(&mut self) {
        if self.move_count == 0 {
            return;
        }
        self.move_count -= 1;
        if !SNAP_SKIP {
            self.side_key();
        }
        let o = self.to_move;
        let p = 3 - o;
        self.to_move = p;
        self.winner = 0;
        self.win_reason = 0;
        let c = self.hist[self.move_count] as usize;
        let mut ncap = self.cap_count[self.move_count];
        while ncap > 0 {
            let b2 = self.cap_stack.pop().unwrap() as usize;
            let b1 = self.cap_stack.pop().unwrap() as usize;
            self.put::<FULL, BB, true>(b2, o, true);
            self.put::<FULL, BB, true>(b1, o, true);
            let k = self.captures[p as usize];
            if !SNAP_SKIP {
                self.cap_key(p, k);
            }
            self.captures[p as usize] -= 1;
            if !SNAP_SKIP {
                self.cap_key(p, k - 1);
            }
            ncap -= 2;
        }
        self.put::<FULL, BB, true>(c, p, false);
        // `snapundo`: the keys, `bt` and `ct` from the make's snapshot (debug builds: compared with the updates above)
        #[cfg(feature = "snapundo")]
        self.snap_pop();
        #[cfg(all(feature = "capfacts", debug_assertions))]
        if let Err(e) = self.check_capfacts() {
            panic!("capfacts after the undo of {}: {e}", cell_name(c));
        }
    }

    /// `bb-opt`: the directions (bit i: toward `DIRS8[i]`) in which the stone of p just placed at c captures a pair,
    /// from the line words. All eight at once equal the board test of `make_gen` one by one: a capture removes
    /// two stones on its own line, on its side of c, which no other direction's test reads.
    #[cfg(all(feature = "bb-opt", not(feature = "capfacts")))]
    #[inline(always)]
    fn capture_dirs(&self, c: usize, p: u8) -> u32 {
        let bt = crate::bitboard::bb_tables();
        let (pi, oi) = (p as usize, 3 - p as usize);
        let mut caps = 0u32;
        for (k, &(slot, j)) in bt.geo[c].iter().enumerate() {
            let s = slot as usize;
            let off = bt.off[s];
            // phantom bits (off the board) hold no stones here
            let (m, w) = (self.lw[pi][s] & !off, self.lw[oi][s] & !off);
            let j = j as u32;
            // c is bit j + 4; toward DIRS8[2k] (up the line): the other's at j + 5, j + 6 and mine at j + 7;
            // toward DIRS8[2k + 1]: the other's at j + 3, j + 2 and mine at j + 1
            let up = (w >> (j + 5)) & (w >> (j + 6)) & (m >> (j + 7)) & 1;
            let down = (w >> (j + 3)) & (w >> (j + 2)) & (m >> (j + 1)) & 1;
            caps |= (up | down << 1) << (2 * k);
        }
        caps
    }
    /// The board test `capture_dirs` replaces (debug checks).
    #[cfg(feature = "bb-opt")]
    #[allow(dead_code)]
    fn capture_dirs_board(&self, c: usize, p: u8) -> u32 {
        let o = 3 - p;
        let mut caps = 0u32;
        for (i, d) in DIRS8.into_iter().enumerate() {
            let (c1, c2, c3) = ((c as isize + d) as usize, (c as isize + 2 * d) as usize, (c as isize + 3 * d) as usize);
            if self.board[c1] == o && self.board[c2] == o && self.board[c3] == p {
                caps |= 1 << i;
            }
        }
        caps
    }

    #[inline(always)]
    /// One stone update of a make (INV false) or of an undo (INV true: the inverse of a make's update). Returns the
    /// directions in which a placed stone captures (`capfacts`; 0 without it).
    fn put<const FULL: bool, const BB: bool, const INV: bool>(&mut self, c: usize, p: u8, add: bool) -> u32 {
        #[cfg(feature = "bitboard")]
        if BB {
            return self.set_stone_bb::<INV>(c, p, add);
        }
        self.set_stone::<FULL, INV>(c, p, add)
    }

    /// `make` that updates only the line words (`bitboard`), the keys, the board, the stone list, captures,
    /// history, winner and side to move: `cnt`, `kc`, `line` and `near` are left stale until the matching
    /// `undo_bb`. For the continuous-four solver, which then reads only the line words.
    #[cfg(feature = "bitboard")]
    pub fn make_bb(&mut self, c: usize) {
        #[cfg(debug_assertions)]
        {
            self.light_depth += 1;
        }
        self.make_gen::<false, true>(c);
    }
    /// Undo the last move, made by `make_bb`.
    #[cfg(feature = "bitboard")]
    pub fn undo_bb(&mut self) {
        #[cfg(debug_assertions)]
        {
            self.light_depth = self.light_depth.saturating_sub(1);
        }
        self.undo_gen::<false, true>();
    }

    /// The line-word part of a stone update: the four lines through c. `capfacts`: also the capture pattern counts;
    /// returns the directions in which the stone captures (bit i: toward `DIRS8[i]`; meaningful for a stone placed
    /// by a make), 0 without `capfacts`.
    #[cfg(feature = "bitboard")]
    #[inline(always)]
    fn bb_update<const INV: bool>(&mut self, c: usize, p: u8, add: bool) -> u32 {
        let bt = crate::bitboard::bb_tables();
        let (pi, oi) = (p as usize, 3 - p as usize);
        let g = &bt.geo[c];
        let (mut ap, mut ao, mut a5) = (0i32, 0i32, 0i32);
        // `bb-opt`: an undo's update takes the entries its make recorded
        #[cfg(feature = "bb-opt")]
        let rec = if INV { self.dts.pop().expect("undo without a make") } else { [0u64; 4] };
        #[cfg(feature = "bb-opt")]
        let mut new = [0u64; 4];
        // `capfacts`: the pattern count changes (wrapping bytes: the sum of four lines is within -8..8) and directions
        #[cfg(feature = "capfacts")]
        let (mut acp, mut aco, mut dirs) = (0u8, 0u8, 0u32);
        #[allow(unused_variables)]
        for (k, &(slot, j)) in g.iter().enumerate() {
            let (slot, j) = (slot as usize, j as u32);
            let bit = 1u32 << (j + 4);
            if !add {
                self.lw[pi][slot] &= !bit;
            }
            #[cfg(feature = "bb-opt")]
            let e = if INV {
                debug_assert_eq!(rec[k], bt.dt[crate::bitboard::seg_index(self.lw[pi][slot], self.lw[oi][slot], j)]);
                rec[k]
            } else {
                new[k] = bt.dt[crate::bitboard::seg_index(self.lw[pi][slot], self.lw[oi][slot], j)];
                new[k]
            };
            #[cfg(not(feature = "bb-opt"))]
            let e = bt.dt[crate::bitboard::seg_index(self.lw[pi][slot], self.lw[oi][slot], j)];
            #[cfg(not(feature = "capfacts"))]
            let (sp, so, s5) = (e as u16, (e >> 16) as u16, (e >> 32) as u16);
            // `capfacts`: 5-windows in bits 32-39, then the capture facts (`bitboard::cap_facts`) as bytes
            #[cfg(feature = "capfacts")]
            let (sp, so, s5, dcp, dco) = (e as u16, (e >> 16) as u16, (e >> 32) as u8 as u16, (e >> 40) as u8, (e >> 48) as u8);
            #[cfg(feature = "capfacts")]
            {
                dirs |= ((e >> 56) as u32) << (2 * k);
                acp = acp.wrapping_add(dcp);
                aco = aco.wrapping_add(dco);
            }
            if add {
                self.lw[pi][slot] |= bit;
                self.sc[pi][slot] = self.sc[pi][slot].wrapping_add(sp);
                self.sc[oi][slot] = self.sc[oi][slot].wrapping_add(so);
                #[cfg(feature = "capfacts")]
                {
                    self.cc[pi][slot] = self.cc[pi][slot].wrapping_add(dcp);
                    self.cc[oi][slot] = self.cc[oi][slot].wrapping_add(dco);
                }
            } else {
                self.sc[pi][slot] = self.sc[pi][slot].wrapping_sub(sp);
                self.sc[oi][slot] = self.sc[oi][slot].wrapping_sub(so);
                #[cfg(feature = "capfacts")]
                {
                    self.cc[pi][slot] = self.cc[pi][slot].wrapping_sub(dcp);
                    self.cc[oi][slot] = self.cc[oi][slot].wrapping_sub(dco);
                }
            }
            ap += sp as i16 as i32;
            ao += so as i16 as i32;
            a5 += s5 as i16 as i32;
        }
        #[cfg(feature = "bb-opt")]
        if !INV {
            self.dts.push(new);
        }
        // `snapundo`: a release undo leaves `bt` and `ct` to the snapshot (the line words, `sc` and `cc` are done above)
        if INV && SNAP_SKIP {
            #[cfg(feature = "capfacts")]
            return dirs;
            #[cfg(not(feature = "capfacts"))]
            return 0;
        }
        // unpack 3s + 256 * 4s (each part small)
        let (p4, o4) = ((ap + 128) >> 8, (ao + 128) >> 8);
        let (p3, o3) = (ap - (p4 << 8), ao - (o4 << 8));
        if add {
            self.bt[pi][0] += p3;
            self.bt[pi][1] += p4;
            self.bt[pi][2] += a5;
            self.bt[oi][0] += o3;
            self.bt[oi][1] += o4;
        } else {
            self.bt[pi][0] -= p3;
            self.bt[pi][1] -= p4;
            self.bt[pi][2] -= a5;
            self.bt[oi][0] -= o3;
            self.bt[oi][1] -= o4;
        }
        #[cfg(feature = "capfacts")]
        {
            let (dp, dq) = (acp as i8 as i32, aco as i8 as i32);
            if add {
                self.ct[pi] += dp;
                self.ct[oi] += dq;
            } else {
                self.ct[pi] -= dp;
                self.ct[oi] -= dq;
            }
            dirs
        }
        #[cfg(not(feature = "capfacts"))]
        0
    }

    /// The proximity maps' update for a stone at c (on the board): each row of a square is one 8-byte add of 1s
    /// (no byte overflows: a count is at most 49), 15 adds instead of 83 byte updates.
    #[cfg(feature = "bitboard")]
    #[inline(always)]
    fn near_swar(&mut self, c: usize, add: bool) {
        for r in 1..=3usize {
            let ones = 0x0101_0101_0101_0101u64 >> (8 * (7 - 2 * r));
            let nr = &mut self.near[r - 1];
            for dy in 0..=2 * r {
                let s0 = c + dy * W - r * W - r;
                // the 8 bytes from s0, or the last 8 of the array with the 1s shifted up to s0
                let (s, m) = if s0 + 8 <= SIZE { (s0, ones) } else { (SIZE - 8, ones << (8 * (s0 + 8 - SIZE))) };
                let b: &mut [u8; 8] = (&mut nr[s..s + 8]).try_into().unwrap();
                let v = u64::from_le_bytes(*b);
                *b = (if add { v.wrapping_add(m) } else { v.wrapping_sub(m) }).to_le_bytes();
            }
        }
    }

    /// The 8 keys' update for a stone of p at c: one cache line of deltas (two vector XORs).
    #[cfg(feature = "bitboard")]
    #[inline(always)]
    fn bb_keys(&mut self, c: usize, p: u8) {
        let z = &crate::bitboard::bb_tables().zk[p as usize * SIZE + c].0;
        for s in 0..8 {
            self.keys[s] ^= z[s];
        }
    }

    /// `snapundo`: pushes the make's snapshot onto `dts` (3 entries): the 8 keys, then `bt[1]`, `bt[2]` and `ct[1..=2]`
    /// as 32-bit halves.
    #[cfg(feature = "snapundo")]
    #[inline(always)]
    fn snap_push(&mut self) {
        let k = &self.keys;
        let (b, t) = (&self.bt, &self.ct);
        let w = |lo: i32, hi: i32| lo as u32 as u64 | (hi as u32 as u64) << 32;
        let s = [
            [k[0], k[1], k[2], k[3]],
            [k[4], k[5], k[6], k[7]],
            [w(b[1][0], b[1][1]), w(b[1][2], b[2][0]), w(b[2][1], b[2][2]), w(t[1], t[2])],
        ];
        self.dts.extend_from_slice(&s);
    }
    /// `snapundo`: pops the snapshot of the make being undone (after its stone updates popped theirs) and restores the
    /// keys, `bt` and `ct` from it. Debug builds: the undo also replayed the updates; they must give the same values.
    #[cfg(feature = "snapundo")]
    #[inline(always)]
    fn snap_pop(&mut self) {
        let n = self.dts.len().checked_sub(3).expect("undo without a make (snapshot)");
        let s = &self.dts[n..];
        let keys = [s[0][0], s[0][1], s[0][2], s[0][3], s[1][0], s[1][1], s[1][2], s[1][3]];
        let (lo, hi) = (|x: u64| x as u32 as i32, |x: u64| (x >> 32) as u32 as i32);
        let e = s[2];
        let bt = [[0i32; 3], [lo(e[0]), hi(e[0]), lo(e[1])], [hi(e[1]), lo(e[2]), hi(e[2])]];
        let ct = [self.ct[0], lo(e[3]), hi(e[3])];
        debug_assert!(self.keys == keys, "snapundo: keys after the undo {:x?}, snapshot {keys:x?}", &self.keys[..]);
        debug_assert!(self.bt[1..] == bt[1..], "snapundo: bt after the undo {:?}, snapshot {bt:?}", self.bt);
        debug_assert!(self.ct == ct, "snapundo: ct after the undo {:?}, snapshot {ct:?}", self.ct);
        self.keys.copy_from_slice(&keys);
        self.bt[1] = bt[1];
        self.bt[2] = bt[2];
        self.ct = ct;
        self.dts.truncate(n);
    }

    /// `set_stone` for `make_bb`: line words, keys, board and stone list (no window counts).
    #[cfg(feature = "bitboard")]
    #[inline(always)]
    fn set_stone_bb<const INV: bool>(&mut self, c: usize, p: u8, add: bool) -> u32 {
        let dirs = self.bb_update::<INV>(c, p, add);
        if !(INV && SNAP_SKIP) {
            self.bb_keys(c, p);
        }
        if add {
            self.board[c] = p;
            self.stone_at[c] = self.n_stones as i16;
            self.stones[self.n_stones] = c as u16;
            self.n_stones += 1;
        } else {
            self.board[c] = EMPTY;
            let i = self.stone_at[c] as usize;
            self.n_stones -= 1;
            let last = self.stones[self.n_stones];
            self.stones[i] = last;
            self.stone_at[last as usize] = i as i16;
            self.stone_at[c] = -1;
        }
        dirs
    }

    /// Tests: the line-word counters agree with the window counts.
    #[cfg(feature = "bitboard")]
    pub fn check_bb(&self) -> Result<(), String> {
        for p in 1..=2usize {
            for (k, i) in [(0usize, 3usize), (1, 4), (2, 5)] {
                if self.bt[p][k] != self.kc[p][i] {
                    return Err(format!("bt[{p}][{k}] = {} but kc[{p}][{i}] = {}", self.bt[p][k], self.kc[p][i]));
                }
            }
        }
        Ok(())
    }

    /// hot-a6: leaves the stone list (and the history past `move_count`) exactly as `make(r)` then `undo()` would,
    /// without playing r: an undone capture puts the captured stones back at the end of the list, and the list's
    /// order steers later scans, so a skipped answer must reorder it the same way to keep the search identical.
    #[cfg(feature = "hot-a6")]
    pub fn a6_stone_order(&mut self, r: usize) {
        let p = self.to_move;
        let o = 3 - p;
        let mut caps = [0u16; 16];
        let mut n = 0;
        for d in DIRS8 {
            let (c1, c2, c3) = ((r as isize + d) as usize, (r as isize + 2 * d) as usize, (r as isize + 3 * d) as usize);
            if self.board[c1] == o && self.board[c2] == o && self.board[c3] == p {
                caps[n] = c1 as u16;
                caps[n + 1] = c2 as u16;
                n += 2;
            }
        }
        self.hist[self.move_count] = r as u16;
        self.cap_count[self.move_count] = n as u8;
        self.list_add(r);
        for i in (0..n).step_by(2) {
            self.list_remove(caps[i] as usize);
            self.list_remove(caps[i + 1] as usize);
        }
        for i in (0..n).step_by(2).rev() {
            self.list_add(caps[i + 1] as usize);
            self.list_add(caps[i] as usize);
        }
        self.list_remove(r);
    }
    /// `zcount`: leaves the stone list exactly as a make of r (by the side to move) then its undo would, without
    /// playing r, given the stones r captures in the make's order (DIRS8, each pair nearer stone first: the top of
    /// the capture stack after the make). The history entries past `move_count` already hold what that make would
    /// write (r was made and undone just before, by `Vcf::defend_bb`).
    #[cfg(feature = "zcount")]
    pub fn list_make_undo(&mut self, r: usize, caps: &[u16]) {
        debug_assert_eq!(self.hist[self.move_count] as usize, r);
        debug_assert_eq!(self.cap_count[self.move_count] as usize, caps.len());
        // the same list operations in the same order (with no capture: added at the end and removed from there, which
        // leaves r in the slot past the end, as the make did)
        self.list_add(r);
        for &c in caps {
            self.list_remove(c as usize);
        }
        for i in (0..caps.len()).step_by(2).rev() {
            self.list_add(caps[i + 1] as usize);
            self.list_add(caps[i] as usize);
        }
        self.list_remove(r);
    }
    /// The stones the last move captured, in the make's order (empty at the start).
    #[inline]
    pub fn last_captured_cells(&self) -> &[u16] {
        let n = self.last_captured();
        &self.cap_stack[self.cap_stack.len() - n..]
    }
    #[cfg(any(feature = "hot-a6", feature = "zcount"))]
    #[inline(always)]
    fn list_add(&mut self, c: usize) {
        self.stone_at[c] = self.n_stones as i16;
        self.stones[self.n_stones] = c as u16;
        self.n_stones += 1;
    }
    #[cfg(any(feature = "hot-a6", feature = "zcount"))]
    #[inline(always)]
    fn list_remove(&mut self, c: usize) {
        let i = self.stone_at[c] as usize;
        self.n_stones -= 1;
        let last = self.stones[self.n_stones];
        self.stones[i] = last;
        self.stone_at[last as usize] = i as i16;
        self.stone_at[c] = -1;
    }

    pub fn last_captured(&self) -> usize {
        if self.move_count == 0 { 0 } else { self.cap_count[self.move_count - 1] as usize }
    }
    pub fn is_full(&self) -> bool {
        self.n_stones >= N * N
    }

    #[inline]
    pub fn canon_sym(&self) -> usize {
        let mut bs = 0;
        for s in 1..8 {
            if self.keys[s] < self.keys[bs] {
                bs = s;
            }
        }
        bs
    }
    #[inline]
    pub fn canon_key(&self) -> u64 {
        let mut k = self.keys[0];
        for s in 1..8 {
            k = k.min(self.keys[s]);
        }
        k
    }
    /// The df-pn table key: `canon_key`, or under `--lattice-sym` the lattice-canonical key (src/ib.rs).
    #[inline]
    pub fn tkey(&self) -> u64 {
        if crate::ib::lattice() { crate::ib::canon(self).key } else { self.canon_key() }
    }
    pub fn stabilizer(&self) -> Vec<usize> {
        (0..8).filter(|&s| self.keys[s] == self.keys[0]).collect()
    }

    /// A cell where p captures right now (feature `bitboard`: from the line words, the same cell).
    pub fn find_capture(&self, p: u8) -> Option<usize> {
        #[cfg(feature = "bitboard")]
        return self.find_capture_bb(p);
        #[cfg(not(feature = "bitboard"))]
        self.find_capture_scan(p)
    }
    /// `find_capture` by a scan of the stone list.
    pub fn find_capture_scan(&self, p: u8) -> Option<usize> {
        let o = 3 - p;
        let b = &self.board;
        for i in 0..self.n_stones {
            let a = self.stones[i] as usize;
            if b[a] != p {
                continue;
            }
            for d in DIRS8 {
                let a1 = (a as isize + d) as usize;
                if b[a1] != o {
                    continue;
                }
                let a2 = (a as isize + 2 * d) as usize;
                let a3 = (a as isize + 3 * d) as usize;
                if b[a2] == o && b[a3] == EMPTY {
                    return Some(a3);
                }
            }
        }
        None
    }
    /// All capture cells for p (deduplicated), appended to out (feature `bitboard`: from the line words, the same
    /// cells in the same order).
    pub fn capture_moves(&self, p: u8, out: &mut Vec<u16>) {
        #[cfg(feature = "bitboard")]
        return self.capture_moves_bb(p, out);
        #[cfg(not(feature = "bitboard"))]
        self.capture_moves_scan(p, out)
    }
    /// `capture_moves` by a scan of the stone list.
    pub fn capture_moves_scan(&self, p: u8, out: &mut Vec<u16>) {
        let o = 3 - p;
        let b = &self.board;
        let start = out.len();
        for i in 0..self.n_stones {
            let a = self.stones[i] as usize;
            if b[a] != p {
                continue;
            }
            for d in DIRS8 {
                let a1 = (a as isize + d) as usize;
                if b[a1] != o {
                    continue;
                }
                let a2 = (a as isize + 2 * d) as usize;
                let a3 = (a as isize + 3 * d) as usize;
                if b[a2] == o && b[a3] == EMPTY {
                    let c = a3 as u16;
                    if !out[start..].contains(&c) {
                        out.push(c);
                    }
                }
            }
        }
    }
    /// Number of capture cells for p (pairs that can be taken, counted per cell).
    pub fn capture_threats(&self, p: u8) -> i32 {
        #[cfg(feature = "bitboard")]
        return self.capture_count_bb(p);
        #[cfg(not(feature = "bitboard"))]
        self.capture_threats_scan(p)
    }
    /// `capture_threats` by a scan of the stone list.
    pub fn capture_threats_scan(&self, p: u8) -> i32 {
        let o = 3 - p;
        let b = &self.board;
        let mut n = 0;
        for i in 0..self.n_stones {
            let a = self.stones[i] as usize;
            if b[a] != p {
                continue;
            }
            for d in DIRS8 {
                let a1 = (a as isize + d) as usize;
                if b[a1] != o {
                    continue;
                }
                if b[(a as isize + 2 * d) as usize] == o && b[(a as isize + 3 * d) as usize] == EMPTY {
                    n += 1;
                }
            }
        }
        n
    }
    /// Empty cells completing a five for p, appended (deduplicated against what this call added). Feature
    /// `bitboard`: from the line words, the same cells in the same order.
    pub fn five_cells(&self, p: u8, out: &mut Vec<u16>) {
        #[cfg(feature = "bitboard")]
        return self.five_cells_bb(p, out);
        #[cfg(not(feature = "bitboard"))]
        self.five_cells_scan(p, out)
    }
    /// `five_cells` from the window counts.
    pub fn five_cells_scan(&self, p: u8, out: &mut Vec<u16>) {
        if self.kc[p as usize][4] == 0 {
            return;
        }
        let t = tables();
        let start = out.len();
        let (mine, theirs) = (&self.cnt[p as usize], &self.cnt[3 - p as usize]);
        // the windows holding four of p and none of the other colour, in increasing order, found 32 at a time by a
        // branch-free mask; there are exactly kc[p][4] of them, so the scan stops at the last one
        let mut left = self.kc[p as usize][4];
        let mut base = 0;
        while base < NWIN {
            let mut mask = if base + 32 <= NWIN {
                four_mask::<32>(mine[base..base + 32].try_into().unwrap(), theirs[base..base + 32].try_into().unwrap())
            } else {
                four_mask::<{ NWIN % 32 }>(mine[base..].try_into().unwrap(), theirs[base..].try_into().unwrap())
            };
            while mask != 0 {
                let w = base + mask.trailing_zeros() as usize;
                mask &= mask - 1;
                for &c in &t.win_cells[w] {
                    if self.board[c as usize] == EMPTY {
                        if !out[start..].contains(&c) {
                            out.push(c);
                        }
                        break;
                    }
                }
                left -= 1;
                if left == 0 {
                    return;
                }
            }
            base += 32;
        }
        debug_assert!(left == 0, "kc[{p}][4] does not match the window counts");
    }
    /// A move that wins at once for p.
    pub fn winning_move(&self, p: u8) -> Option<usize> {
        #[cfg(feature = "bitboard")]
        {
            if self.bb_n4(p) {
                return self.first_five_cell_bb(p);
            }
            if self.captures[p as usize] == 4 {
                return self.find_capture_bb(p);
            }
            return None;
        }
        #[allow(unreachable_code)]
        if self.kc[p as usize][4] > 0 {
            #[cfg(feature = "hot-a4")]
            if let Some(c) = self.first_five_cell(p) {
                return Some(c);
            }
            #[cfg(not(feature = "hot-a4"))]
            {
                let mut v = Vec::with_capacity(4);
                self.five_cells(p, &mut v);
                if let Some(&c) = v.first() {
                    return Some(c as usize);
                }
            }
        }
        if self.captures[p as usize] == 4 {
            return self.find_capture(p);
        }
        None
    }

    /// The first cell `five_cells` would list (the empty cell of the lowest four-window of p), without a Vec.
    #[cfg(feature = "hot-a4")]
    pub fn first_five_cell(&self, p: u8) -> Option<usize> {
        if self.kc[p as usize][4] == 0 {
            return None;
        }
        let t = tables();
        let (mine, theirs) = (&self.cnt[p as usize], &self.cnt[3 - p as usize]);
        let mut base = 0;
        while base < NWIN {
            let mut mask = if base + 32 <= NWIN {
                four_mask::<32>(mine[base..base + 32].try_into().unwrap(), theirs[base..base + 32].try_into().unwrap())
            } else {
                four_mask::<{ NWIN % 32 }>(mine[base..].try_into().unwrap(), theirs[base..].try_into().unwrap())
            };
            while mask != 0 {
                let w = base + mask.trailing_zeros() as usize;
                mask &= mask - 1;
                for &c in &t.win_cells[w] {
                    if self.board[c as usize] == EMPTY {
                        return Some(c as usize);
                    }
                }
            }
            base += 32;
        }
        None
    }

    /// Rebuilds the counters from the board, for tests.
    pub fn check_counters(&self) -> Result<(), String> {
        let t = tables();
        let mut kc = [[0i32; 6]; 3];
        for (w, cells) in t.win_cells.iter().enumerate() {
            let mut c = [0u8; 3];
            for &x in cells {
                let v = self.board[x as usize];
                if v == 1 || v == 2 {
                    c[v as usize] += 1;
                }
            }
            if c[1] != self.cnt[1][w] || c[2] != self.cnt[2][w] {
                return Err(format!("window {w} count mismatch"));
            }
            if c[2] == 0 {
                kc[1][c[1] as usize] += 1;
            }
            if c[1] == 0 {
                kc[2][c[2] as usize] += 1;
            }
        }
        #[cfg(not(feature = "noline"))]
        for &c in &t.onboard {
            let c = c as usize;
            for p in 1..=2usize {
                let o = 3 - p;
                let (a, b) = (t.cw_start[c] as usize, t.cw_start[c + 1] as usize);
                let v: i32 = t.cell_wins[a..b].iter().map(|&w| LINE_F[self.cnt[p][w as usize] as usize][self.cnt[o][w as usize] as usize]).sum();
                if v != self.line[p][c] {
                    return Err(format!("line mismatch at {} for {p}: {} vs {v}", cell_name(c), self.line[p][c]));
                }
            }
        }
        if kc != self.kc {
            return Err(format!("kc mismatch {:?} vs {:?}", kc, self.kc));
        }
        Ok(())
    }

    /// For tests: the first field where two positions differ. `exact`: every field byte for byte, the stone list's
    /// order and the history past `move_count` included (two identical searches leave identical positions).
    /// Otherwise the game state: the stone list as a set (an undone capture puts the captured stones back at the
    /// end of the list, so a search can reorder it) and the history up to `move_count`.
    pub fn state_diff(&self, other: &Position, exact: bool) -> Option<String> {
        macro_rules! cmp {
            ($($f:ident),*) => {$(
                if self.$f != other.$f {
                    return Some(stringify!($f).to_string());
                }
            )*};
        }
        cmp!(tournament, board, cnt, kc, near, n_stones, captures, to_move, move_count, winner, win_reason, keys, cap_stack);
        #[cfg(not(feature = "noline"))]
        cmp!(line);
        #[cfg(feature = "bb-opt")]
        cmp!(dts);
        #[cfg(feature = "capfacts")]
        cmp!(cc, ct);
        if self.hist[..self.move_count] != other.hist[..self.move_count] {
            return Some("hist".into());
        }
        if self.cap_count[..self.move_count] != other.cap_count[..self.move_count] {
            return Some("cap_count".into());
        }
        if exact {
            cmp!(hist, cap_count, stones, stone_at);
            #[cfg(debug_assertions)]
            cmp!(light_depth);
        } else {
            let (mut a, mut b) = (self.stones[..self.n_stones].to_vec(), other.stones[..self.n_stones].to_vec());
            a.sort_unstable();
            b.sort_unstable();
            if a != b {
                return Some("stones (as a set)".into());
            }
            for (pos, n) in [(self, "self"), (other, "other")] {
                for c in 0..SIZE {
                    let i = pos.stone_at[c];
                    let ok = if pos.board[c] == 1 || pos.board[c] == 2 { i >= 0 && (i as usize) < pos.n_stones && pos.stones[i as usize] as usize == c } else { i == -1 };
                    if !ok {
                        return Some(format!("stone_at of {n} at {c}"));
                    }
                }
            }
        }
        None
    }
}
