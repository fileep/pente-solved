//! The memory and slot layouts of `Table` (dfpn.rs).
//!
//! * `Wide` (every build): buckets of 4 slots of 3 words, 96 bytes: (key ^ slot_check(d1, d2), d1, d2) with
//!   d1 = pn | dn << 32 and d2 = best | width << 16 | work << 24 | generation << 56. A bucket spans 2 cache lines.
//! * `Compact` (feature `tt16`, lab A19, docs/lab/a11-tt16.md): buckets of 4 slots of 2 words, 64 bytes, one cache
//!   line. Word A = pn | dn << 30 | s0..3 << 60, word B = best | width << 10 | work code << 18 | s4..41 << 26: pn
//!   and dn take 30 bits (they never exceed `INF` = 2^30 - 1), the best move 10 (`NOMOVE` as 1023), the work 8
//!   (`work_code`: exact below 32, then 3 bits of mantissa, so it keeps its bit length and loses at most 1/8). The
//!   42 bits s are the key's bits 0..20 and 42..64 xor a hash of the data bits of both words. The bucket index is
//!   key bits 20.. (at least 22 bits: a compact table has at least 2^22 buckets, 256 MB), so a slot that matches
//!   matches all 64 key bits, as a wide one does, and the full key is recovered for proof files. A slot torn between
//!   two writes (word A of one, word B of another) fails the check except with probability 2^-42 (wide: 2^-64).
//!   No generation: `POLICY_AGED` tables, and tables under 256 MB, stay wide (`Table::compact`).
//! * `Slots`: the zeroed words, 64-byte aligned, on large pages with `--large-pages` (`set_large_pages`, Windows:
//!   needs the "Lock pages in memory" right; without it the table falls back to normal pages).

use super::{Entry, slot_check};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};

/// A slot layout: how 4 slots of a bucket hold entries.
pub(crate) trait Layout {
    /// words per bucket, words per slot
    const BUCKET: usize;
    const SLOT: usize;
    type Raw: Copy;
    fn load(w: &[AtomicU64], i: usize) -> Self::Raw;
    fn empty(r: Self::Raw) -> bool;
    fn entry(r: Self::Raw) -> Entry;
    /// the slot holds `key`
    fn is(r: Self::Raw, key: u64) -> bool;
    /// The key a filled slot of bucket `b` holds. A torn slot reads back as a pseudo-random key, which the caller
    /// catches (most of the time) as belonging to another bucket.
    fn key(r: Self::Raw, b: usize) -> u64;
    /// the generation the entry was stored in (`POLICY_AGED`; compact slots keep none)
    fn stamp(r: Self::Raw) -> u8;
    /// the entry as a slot holds it (compact: the work rounded down to its code)
    fn norm(e: Entry) -> Entry;
    fn store(w: &[AtomicU64], i: usize, key: u64, e: &Entry, g: u8);
    /// stamps a slot read as `r` with generation `g` (a race with a writer can only lose the slot, as a torn write
    /// does)
    fn restamp(w: &[AtomicU64], i: usize, key: u64, r: Self::Raw, g: u8);
}

pub(crate) struct Wide;

impl Wide {
    #[inline]
    pub(crate) fn pack(e: &Entry) -> (u64, u64) {
        (e.pn as u64 | (e.dn as u64) << 32, e.best as u64 | (e.width as u64) << 16 | (e.work as u64) << 24)
    }
    #[inline]
    pub(crate) fn unpack(d1: u64, d2: u64) -> Entry {
        Entry { pn: d1 as u32, dn: (d1 >> 32) as u32, best: d2 as u16, width: (d2 >> 16) as u8, work: (d2 >> 24) as u32 }
    }
}

impl Layout for Wide {
    const BUCKET: usize = 12;
    const SLOT: usize = 3;
    type Raw = (u64, u64, u64);
    #[inline(always)]
    fn load(w: &[AtomicU64], i: usize) -> Self::Raw {
        (w[i].load(Relaxed), w[i + 1].load(Relaxed), w[i + 2].load(Relaxed))
    }
    #[inline(always)]
    fn empty(r: Self::Raw) -> bool {
        (r.1 | r.2) == 0
    }
    #[inline(always)]
    fn entry(r: Self::Raw) -> Entry {
        Wide::unpack(r.1, r.2)
    }
    #[inline(always)]
    fn is(r: Self::Raw, key: u64) -> bool {
        r.0 ^ slot_check(r.1, r.2) == key
    }
    #[inline(always)]
    fn key(r: Self::Raw, _b: usize) -> u64 {
        r.0 ^ slot_check(r.1, r.2)
    }
    #[inline(always)]
    fn stamp(r: Self::Raw) -> u8 {
        (r.2 >> 56) as u8
    }
    #[inline(always)]
    fn norm(e: Entry) -> Entry {
        e
    }
    #[inline(always)]
    fn store(w: &[AtomicU64], i: usize, key: u64, e: &Entry, g: u8) {
        let (d1, d2) = Wide::pack(e);
        let d2 = d2 | (g as u64) << 56;
        w[i + 1].store(d1, Relaxed);
        w[i + 2].store(d2, Relaxed);
        w[i].store(key ^ slot_check(d1, d2), Relaxed);
    }
    fn restamp(w: &[AtomicU64], i: usize, key: u64, r: Self::Raw, g: u8) {
        let n2 = (r.2 & !(0xff << 56)) | (g as u64) << 56;
        if w[i + 2].compare_exchange(r.2, n2, Relaxed, Relaxed).is_ok() {
            w[i].store(key ^ slot_check(r.1, n2), Relaxed);
        }
    }
}

/// The 8-bit work code of compact slots: works below 32 exactly, larger ones as their leading bit and the 3 bits
/// below it (rounded down: at most 1/8 lost, bit length kept, so `work_bucket` and the proof files' work cut-offs,
/// which go by bit length, see the same value). Monotonic; u32::MAX is code 247.
#[cfg_attr(not(feature = "tt16"), allow(dead_code))]
#[inline]
pub(crate) fn work_code(w: u32) -> u8 {
    if w < 32 {
        w as u8
    } else {
        let e = 31 - w.leading_zeros();
        (32 + (e - 5) * 8 + ((w >> (e - 3)) & 7)) as u8
    }
}

#[cfg_attr(not(feature = "tt16"), allow(dead_code))]
#[inline]
pub(crate) fn work_value(c: u8) -> u32 {
    if c < 32 {
        c as u32
    } else {
        let c = c as u32 - 32;
        (8 | (c & 7)) << (c / 8 + 2)
    }
}

/// Compact tables have at least this many buckets: the bucket index then covers key bits 20..42, which the slots
/// do not hold.
pub(crate) const COMPACT_MIN_BUCKETS: usize = 1 << 22;

#[cfg(feature = "tt16")]
pub(crate) struct Compact;

#[cfg(feature = "tt16")]
mod compact {
    use super::*;
    use crate::dfpn::{INF, NOMOVE};
    const M30: u64 = (1 << 30) - 1;
    const LOW20: u64 = (1 << 20) - 1;
    /// key bits 20..42: the bucket index's lowest 22 bits
    const MID22: u64 = ((1 << 22) - 1) << 20;
    const DATA_A: u64 = (1 << 60) - 1;
    const DATA_B: u64 = (1 << 26) - 1;
    const BEST_NONE: u64 = 1023;

    /// the 42 key bits a slot holds: 0..20 and 42..64
    #[inline(always)]
    fn kbits(key: u64) -> u64 {
        (key & LOW20) | (key >> 42) << 20
    }
    /// what the slot's 42 check bits hold besides the key bits (a hash of both words' data bits)
    #[inline(always)]
    fn hash(a: u64, b: u64) -> u64 {
        slot_check(a & DATA_A, b & DATA_B) >> 22
    }
    #[inline(always)]
    fn field(a: u64, b: u64) -> u64 {
        (a >> 60) | (b >> 26) << 4
    }

    impl Layout for Compact {
        const BUCKET: usize = 8;
        const SLOT: usize = 2;
        type Raw = (u64, u64);
        #[inline(always)]
        fn load(w: &[AtomicU64], i: usize) -> Self::Raw {
            (w[i].load(Relaxed), w[i + 1].load(Relaxed))
        }
        #[inline(always)]
        fn empty(r: Self::Raw) -> bool {
            (r.0 | r.1) == 0
        }
        #[inline(always)]
        fn entry(r: Self::Raw) -> Entry {
            let (a, b) = r;
            let m = b & 1023;
            Entry {
                pn: (a & M30) as u32,
                dn: (a >> 30 & M30) as u32,
                best: if m == BEST_NONE { NOMOVE } else { m as u16 },
                width: (b >> 10) as u8,
                work: work_value((b >> 18) as u8),
            }
        }
        #[inline(always)]
        fn is(r: Self::Raw, key: u64) -> bool {
            field(r.0, r.1) ^ hash(r.0, r.1) == kbits(key)
        }
        #[inline(always)]
        fn key(r: Self::Raw, b: usize) -> u64 {
            let s = field(r.0, r.1) ^ hash(r.0, r.1);
            (s & LOW20) | (s >> 20) << 42 | ((b as u64) << 20 & MID22)
        }
        #[inline(always)]
        fn stamp(_r: Self::Raw) -> u8 {
            0
        }
        #[inline(always)]
        fn norm(e: Entry) -> Entry {
            debug_assert!(e.pn <= INF && e.dn <= INF, "pn {} dn {} above INF", e.pn, e.dn);
            debug_assert!(e.best == NOMOVE || (e.best as u64) < BEST_NONE);
            Entry { pn: e.pn.min(INF), dn: e.dn.min(INF), work: work_value(work_code(e.work)), ..e }
        }
        #[inline(always)]
        fn store(w: &[AtomicU64], i: usize, key: u64, e: &Entry, _g: u8) {
            let best = if e.best == NOMOVE { BEST_NONE } else { e.best as u64 & 1023 };
            let a = e.pn.min(INF) as u64 | (e.dn.min(INF) as u64) << 30;
            let b = best | (e.width as u64) << 10 | (work_code(e.work) as u64) << 18;
            let s = kbits(key) ^ hash(a, b);
            w[i].store(a | (s & 15) << 60, Relaxed);
            w[i + 1].store(b | (s >> 4) << 26, Relaxed);
        }
        fn restamp(_w: &[AtomicU64], _i: usize, _key: u64, _r: Self::Raw, _g: u8) {}
    }
}

/// `--large-pages`: tables of 2 MB or more are asked for on large pages (`Slots::zeroed`).
static LARGE_PAGES: AtomicBool = AtomicBool::new(false);

/// Asks for large pages for the tables made from now on (`--large-pages`). Without the "Lock pages in memory"
/// right (Windows) the first such table prints one line and every table falls back to normal pages.
pub fn set_large_pages(on: bool) {
    LARGE_PAGES.store(on, Relaxed);
}

/// The zeroed words of a table: 64-byte aligned (a compact bucket is one cache line), on large pages when asked
/// for and granted.
pub(crate) struct Slots {
    ptr: std::ptr::NonNull<AtomicU64>,
    len: usize,
    /// allocated by `large::alloc` (VirtualAlloc), not by the global allocator
    large: bool,
}

// Atomics only, owned by the table.
unsafe impl Send for Slots {}
unsafe impl Sync for Slots {}

const ALIGN: usize = 64;

impl Slots {
    pub(crate) fn zeroed(words: usize) -> Slots {
        let words = words.max(1);
        let bytes = words * 8;
        if LARGE_PAGES.load(Relaxed) && bytes >= 2 << 20 {
            if let Some(p) = large::alloc(bytes) {
                return Slots { ptr: std::ptr::NonNull::new(p as *mut AtomicU64).unwrap(), len: words, large: true };
            }
        }
        let layout = std::alloc::Layout::from_size_align(bytes, ALIGN).expect("table size");
        // zeroed memory is valid atomics
        let p = unsafe { std::alloc::alloc_zeroed(layout) };
        let Some(ptr) = std::ptr::NonNull::new(p as *mut AtomicU64) else { std::alloc::handle_alloc_error(layout) };
        Slots { ptr, len: words, large: false }
    }
    /// on large pages
    pub(crate) fn large(&self) -> bool {
        self.large
    }
}

impl std::ops::Deref for Slots {
    type Target = [AtomicU64];
    #[inline(always)]
    fn deref(&self) -> &[AtomicU64] {
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len) }
    }
}

impl Drop for Slots {
    fn drop(&mut self) {
        if self.large {
            large::free(self.ptr.as_ptr() as *mut u8);
        } else {
            let layout = std::alloc::Layout::from_size_align(self.len * 8, ALIGN).unwrap();
            unsafe { std::alloc::dealloc(self.ptr.as_ptr() as *mut u8, layout) };
        }
    }
}

/// Large pages on Windows: the process enables SeLockMemoryPrivilege in its own token (AdjustTokenPrivileges),
/// which only works when the account holds the "Lock pages in memory" right; nothing else is changed. Then
/// VirtualAlloc(MEM_LARGE_PAGES | MEM_RESERVE | MEM_COMMIT).
#[cfg(windows)]
mod large {
    use std::ffi::c_void;
    use std::sync::OnceLock;
    type Handle = *mut c_void;
    #[repr(C)]
    struct Luid {
        low: u32,
        high: i32,
    }
    #[repr(C)]
    struct TokenPrivileges {
        count: u32,
        luid: Luid,
        attributes: u32,
    }
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetCurrentProcess() -> Handle;
        fn CloseHandle(h: Handle) -> i32;
        fn GetLastError() -> u32;
        fn GetLargePageMinimum() -> usize;
        fn VirtualAlloc(addr: *mut c_void, size: usize, kind: u32, protect: u32) -> *mut c_void;
        fn VirtualFree(addr: *mut c_void, size: usize, kind: u32) -> i32;
    }
    #[link(name = "advapi32")]
    unsafe extern "system" {
        fn OpenProcessToken(process: Handle, access: u32, token: *mut Handle) -> i32;
        fn LookupPrivilegeValueW(system: *const u16, name: *const u16, luid: *mut Luid) -> i32;
        fn AdjustTokenPrivileges(token: Handle, disable_all: i32, new: *const TokenPrivileges, len: u32, prev: *mut TokenPrivileges, ret_len: *mut u32) -> i32;
    }
    const TOKEN_ADJUST_PRIVILEGES: u32 = 0x20;
    const TOKEN_QUERY: u32 = 0x8;
    const SE_PRIVILEGE_ENABLED: u32 = 2;
    const ERROR_NOT_ALL_ASSIGNED: u32 = 1300;
    const MEM_COMMIT: u32 = 0x1000;
    const MEM_RESERVE: u32 = 0x2000;
    const MEM_LARGE_PAGES: u32 = 0x2000_0000;
    const MEM_RELEASE: u32 = 0x8000;
    const PAGE_READWRITE: u32 = 4;

    /// Enables SeLockMemoryPrivilege in the process token; the large page size, or why not.
    fn enable() -> Result<usize, String> {
        unsafe {
            let page = GetLargePageMinimum();
            if page == 0 {
                return Err("this processor or Windows has no large pages".into());
            }
            let mut token: Handle = std::ptr::null_mut();
            if OpenProcessToken(GetCurrentProcess(), TOKEN_ADJUST_PRIVILEGES | TOKEN_QUERY, &mut token) == 0 {
                return Err(format!("OpenProcessToken failed (error {})", GetLastError()));
            }
            let name: Vec<u16> = "SeLockMemoryPrivilege".encode_utf16().chain(Some(0)).collect();
            let mut tp = TokenPrivileges { count: 1, luid: Luid { low: 0, high: 0 }, attributes: SE_PRIVILEGE_ENABLED };
            let r = if LookupPrivilegeValueW(std::ptr::null(), name.as_ptr(), &mut tp.luid) == 0 {
                Err(format!("LookupPrivilegeValue failed (error {})", GetLastError()))
            } else if AdjustTokenPrivileges(token, 0, &tp, 0, std::ptr::null_mut(), std::ptr::null_mut()) == 0 {
                Err(format!("AdjustTokenPrivileges failed (error {})", GetLastError()))
            } else {
                match GetLastError() {
                    ERROR_NOT_ALL_ASSIGNED => Err("SeLockMemoryPrivilege is not held: this account lacks the \"Lock pages in memory\" right".into()),
                    _ => Ok(page),
                }
            };
            CloseHandle(token);
            r
        }
    }

    pub(super) fn alloc(bytes: usize) -> Option<*mut u8> {
        static PAGE: OnceLock<Option<usize>> = OnceLock::new();
        let page = (*PAGE.get_or_init(|| match enable() {
            Ok(p) => Some(p),
            Err(why) => {
                eprintln!("--large-pages: {why}; the table uses normal pages");
                None
            }
        }))?;
        let size = bytes.div_ceil(page) * page;
        let p = unsafe { VirtualAlloc(std::ptr::null_mut(), size, MEM_LARGE_PAGES | MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE) };
        if p.is_null() {
            let e = unsafe { GetLastError() };
            eprintln!("--large-pages: VirtualAlloc of {:.2} GB of large pages failed (error {e}: not enough contiguous memory?); the table uses normal pages", size as f64 / (1u64 << 30) as f64);
            return None;
        }
        eprintln!("--large-pages: {:.2} GB table on {} KB pages", size as f64 / (1u64 << 30) as f64, page >> 10);
        Some(p as *mut u8)
    }

    pub(super) fn free(p: *mut u8) {
        unsafe { VirtualFree(p as *mut c_void, 0, MEM_RELEASE) };
    }
}

#[cfg(not(windows))]
mod large {
    pub(super) fn alloc(_bytes: usize) -> Option<*mut u8> {
        static ONCE: std::sync::Once = std::sync::Once::new();
        ONCE.call_once(|| eprintln!("--large-pages: only implemented on Windows; the table uses normal pages"));
        None
    }
    pub(super) fn free(_p: *mut u8) {}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn work_code_keeps_bit_length() {
        let mut last = 0u8;
        let mut ws: Vec<u32> = (0..5000).collect();
        ws.extend((5..32).flat_map(|e| [(1u32 << e) - 1, 1 << e, (1 << e) + 1, (3 << (e - 1)) + 7]));
        ws.push(u32::MAX);
        ws.sort();
        for w in ws {
            let c = work_code(w);
            let v = work_value(c);
            assert!(c >= last, "not monotonic at {w}");
            last = c;
            assert!(v <= w && (w - v) as u64 * 8 <= w as u64, "{w} -> {v}");
            assert_eq!(v.leading_zeros(), w.leading_zeros(), "{w} -> {v}");
            assert_eq!(work_code(v), c);
            if w < 32 {
                assert_eq!(v, w);
            }
        }
        assert_eq!(work_code(u32::MAX), 247);
    }
}
