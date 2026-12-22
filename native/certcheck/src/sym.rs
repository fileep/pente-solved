//! TRUSTED. The 8 symmetries of the board about K10, as exact cell and direction maps (Lean: PenteCert/Sym.lean).
//!
//! In centred coordinates u = x - 9, v = y - 9, symmetry s first mirrors (u -> -u) when s & 4, then turns a
//! quarter (u, v) -> (-v, u) (s & 3) times: a signed permutation matrix M_s, so lines map to lines and the 8
//! directions to the 8 directions. These are the engine's maps (board.rs `tables().sym`), which the engine's
//! differential test checks cell by cell; the certificate format names a symmetry by this s.
//!
//! | s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
//! |---|---|---|---|---|---|---|---|---|
//! | image of (x,y) | (x,y) | (18-y,x) | (18-x,18-y) | (y,18-x) | (18-x,y) | (18-y,18-x) | (x,18-y) | (y,x) |
//!
//! For the symmetry lemma (`play (symPos s p) (symCell s m) = symPos s (play p m)`), the fact needed about the
//! rules is the finite table fact `step (symCell s c) (symDir s d) = (step c d).map (symCell s)` for all s < 8,
//! c < 361, d < 8 (decidable; tests/sym.rs checks it), plus `symDir s` permuting the directions and mapping each
//! axis (2a, 2a+1) onto an axis.
use crate::rules::{DIRS8, NCELLS};

/// The image of the centred vector (u, v) under the linear part of symmetry s. (Lean: `symUV`)
pub fn sym_uv(s: u8, u: i32, v: i32) -> (i32, i32) {
    let (mut u, mut v) = (u, v);
    if s & 4 != 0 {
        u = -u;
    }
    for _ in 0..(s & 3) {
        let t = u;
        u = -v;
        v = t;
    }
    (u, v)
}

/// The image of (x, y) under symmetry s (s < 8). (Lean: `symXY`)
pub fn sym_xy(s: u8, x: i32, y: i32) -> (i32, i32) {
    let (u, v) = sym_uv(s, x - 9, y - 9);
    (u + 9, v + 9)
}

/// The image of cell c (< 361) under symmetry s (< 8). (Lean: `symCell`)
pub fn sym_cell(s: u8, c: u16) -> u16 {
    let (x, y) = sym_xy(s, c as i32 % 19, c as i32 / 19);
    (19 * y + x) as u16
}

/// The image of direction d under symmetry s. (Lean: `symDir`)
pub fn sym_dir(s: u8, d: usize) -> usize {
    let (dx, dy) = sym_uv(s, DIRS8[d].0, DIRS8[d].1);
    let mut r = 0;
    for e in 0..8 {
        if DIRS8[e] == (dx, dy) {
            r = e;
        }
    }
    r
}

/// Untrusted helper: the symmetry t with sym_cell(t, sym_cell(s, c)) == c for every cell.
pub fn sym_inv(s: u8) -> u8 {
    (0..8u8).find(|&t| (0..NCELLS as u16).all(|c| sym_cell(t, sym_cell(s, c)) == c)).unwrap_or(0)
}

/// Untrusted helper: the symmetry equal to applying b first, then a.
pub fn sym_compose(a: u8, b: u8) -> u8 {
    (0..8u8).find(|&t| (0..NCELLS as u16).all(|c| sym_cell(t, c) == sym_cell(a, sym_cell(b, c)))).unwrap_or(0)
}
