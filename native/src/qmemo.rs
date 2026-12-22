//! A17 (docs/lab/threat-memo.md): the continuous-four solver's questions, counted by caller kind (feature
//! `qmemo-stats`, off by default; it times and counts, the search is unchanged). Verdict: NO-GO for a memo, the
//! repeated questions carry 1-2% of the solver's time (the move cache, the table and the failure tables already
//! catch the rest).
//!
//! A question is `Vcf::solve` / `solve_zone` / `solve_zone_avoiding` on one position with one set of parameters.
//! Its key (`qkey`) mixes the position's exact key (`keys[0]`: stones, capture counts, side to move) with every
//! parameter that can change the answer: the depth, the node limit, the zone flag, the capture flags, light
//! make / undo, the B14 restriction's salt and the move-order hint. The caller's kind (`threat::QK_*`) is not in
//! it: two callers asking the same question get the same answer.
//!
//! What is not in the key is history: the solver's failure table (it holds only failures found within the node
//! limit, so it decides only whether a search hits its limit) and the stone list's order (capture patterns are
//! ordered by the capturing stone's place in it, and an undone capture appends the captured stones). A memo could
//! store only answers found within the limit; the stats count, for repeats whose question had such an answer
//! before, how often a recomputation hit its limit or answered differently (found / last_ct, zone sets, or only
//! the line and the lists' order).

#![allow(dead_code)]

use crate::threat::QK_NAMES;

#[inline(always)]
pub fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

/// The key of a solver question (never 0).
#[inline]
pub fn qkey(pos_key: u64, depth: i32, limit: u64, flags: u64, salt: u64, hint: &[u16]) -> u64 {
    let mut k = mix(pos_key ^ (depth as u64).wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    k = mix(k ^ limit.wrapping_add(7).wrapping_mul(0xC2B2_AE3D_27D4_EB4F));
    k = mix(k ^ (flags + 1).wrapping_mul(0x1656_67B1_9E37_79F9) ^ salt);
    if !hint.is_empty() {
        let mut h = 0x27D4_EB2F_1656_67C5u64;
        for &c in hint {
            h = mix(h ^ c as u64);
        }
        k = mix(k ^ h);
    }
    k | 1
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub fn now() -> u64 {
    unsafe { core::arch::x86_64::_rdtsc() }
}
#[cfg(not(target_arch = "x86_64"))]
#[inline(always)]
pub fn now() -> u64 {
    0
}

#[cfg(feature = "qmemo-stats")]
pub use stats::{note, report};

#[cfg(feature = "qmemo-stats")]
mod stats {
    use super::*;
    use std::collections::HashMap;
    use std::sync::Mutex;

    /// Identity hasher (the keys are already mixed).
    #[derive(Default)]
    struct IdHash(u64);
    impl std::hash::Hasher for IdHash {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, _: &[u8]) {
            unreachable!()
        }
        fn write_u64(&mut self, x: u64) {
            self.0 = x;
        }
    }
    type IdBuild = std::hash::BuildHasherDefault<IdHash>;

    #[derive(Default, Clone, Copy)]
    struct St {
        calls: u64,
        cyc: u64,
        found: u64,
        cut: u64,
        /// the same question asked before by the same kind
        rep: u64,
        rep_cyc: u64,
        rep_found: u64,
        /// asked before by any kind
        xrep: u64,
        xrep_cyc: u64,
        /// asked before and answered within the limit then (what an unbounded memo would answer)
        ok: u64,
        ok_cyc: u64,
        ok_found: u64,
        /// of those, the recomputation answered differently: found or last_ct (what `terminal` and the hidden
        /// checks read), the zone sets (what the zone callers read, sorted), only the line or the zones' order;
        /// or it hit its limit
        mism: u64,
        mism_zone: u64,
        mism_line: u64,
        cut_after_ok: u64,
        /// hits in a simulated 2^20-entry direct-mapped memo (one per run, all kinds)
        m20: u64,
        m20_cyc: u64,
        /// new questions not stored (the set was full)
        dropped: u64,
    }

    const M20_BITS: u32 = 20;
    const CAP: usize = 80_000_000;

    struct State {
        k: Vec<St>,
        /// question -> the answer found within the limit (found + 2 * last_ct, 0: none yet; the zone sets'
        /// fingerprint; the line's and the zones' order's), kinds that asked
        seen: HashMap<u64, (u32, u16, u64, u64), IdBuild>,
        m20: Vec<u64>,
        t0: std::time::Instant,
        c0: u64,
    }

    static STATE: Mutex<Option<State>> = Mutex::new(None);

    /// One solver call: its kind, question key, cycles, whether it found a win, its last_ct, whether it hit its
    /// node limit, and the fingerprints of its zone sets and of its line and zone lists.
    pub fn note(kind: u8, q: u64, cyc: u64, found: bool, last_ct: u32, cut: bool, fpz: u64, fpl: u64) {
        let mut g = STATE.lock().unwrap();
        let s = g.get_or_insert_with(|| State {
            k: vec![St::default(); QK_NAMES.len()],
            seen: HashMap::with_capacity_and_hasher(1 << 22, IdBuild::default()),
            m20: vec![0; 1 << M20_BITS],
            t0: std::time::Instant::now(),
            c0: now(),
        });
        let fa = 1 + found as u32 + 2 * last_ct;
        let st = &mut s.k[kind as usize];
        st.calls += 1;
        st.cyc += cyc;
        st.found += found as u64;
        st.cut += cut as u64;
        let i = (q >> 1) as usize & ((1 << M20_BITS) - 1);
        if s.m20[i] == q {
            st.m20 += 1;
            st.m20_cyc += cyc;
        } else if !cut {
            s.m20[i] = q;
        }
        let kb = 1u16 << kind;
        match s.seen.get_mut(&q) {
            Some(e) => {
                st.xrep += 1;
                st.xrep_cyc += cyc;
                if e.1 & kb != 0 {
                    st.rep += 1;
                    st.rep_cyc += cyc;
                    st.rep_found += found as u64;
                }
                if e.0 != 0 {
                    st.ok += 1;
                    st.ok_cyc += cyc;
                    st.ok_found += found as u64;
                    if cut {
                        st.cut_after_ok += 1;
                    } else if e.0 != fa {
                        st.mism += 1;
                    } else if e.2 != fpz {
                        st.mism_zone += 1;
                    } else if e.3 != fpl {
                        st.mism_line += 1;
                    }
                } else if !cut {
                    (e.0, e.2, e.3) = (fa, fpz, fpl);
                }
                e.1 |= kb;
            }
            None => {
                if s.seen.len() < CAP {
                    s.seen.insert(q, if cut { (0, kb, 0, 0) } else { (fa, kb, fpz, fpl) });
                } else {
                    st.dropped += 1;
                }
            }
        }
    }

    /// One line per kind and a total; empty if no solver call was counted.
    pub fn report() -> Vec<String> {
        let g = STATE.lock().unwrap();
        let Some(s) = g.as_ref() else { return Vec::new() };
        let secs = s.t0.elapsed().as_secs_f64();
        let hz = (now() - s.c0) as f64 / secs.max(1e-9);
        let mut out = Vec::new();
        let mut tot = St::default();
        let pc = |a: u64, b: u64| if b == 0 { 0.0 } else { 100.0 * a as f64 / b as f64 };
        let line = |name: &str, t: &St| {
            format!(
                "qmemo-stats {name}: {} calls ({} found, {} cut), {:.2} s; repeats same kind {} ({:.1}%, {:.1}% of time, {} found), any kind {} ({:.1}%, {:.1}% of time); answerable {} ({:.1}%, {:.1}% of time, {:.3} s, {} found; {} differ in found/last_ct, {} in zone sets, {} in line or order only, {} cut on recompute); 2^20 memo {} ({:.1}%, {:.1}% of time, {:.3} s); {} not stored",
                t.calls,
                t.found,
                t.cut,
                t.cyc as f64 / hz,
                t.rep,
                pc(t.rep, t.calls),
                pc(t.rep_cyc, t.cyc),
                t.rep_found,
                t.xrep,
                pc(t.xrep, t.calls),
                pc(t.xrep_cyc, t.cyc),
                t.ok,
                pc(t.ok, t.calls),
                pc(t.ok_cyc, t.cyc),
                t.ok_cyc as f64 / hz,
                t.ok_found,
                t.mism,
                t.mism_zone,
                t.mism_line,
                t.cut_after_ok,
                t.m20,
                pc(t.m20, t.calls),
                pc(t.m20_cyc, t.cyc),
                t.m20_cyc as f64 / hz,
                t.dropped
            )
        };
        for (k, t) in s.k.iter().enumerate() {
            if t.calls == 0 {
                continue;
            }
            out.push(line(QK_NAMES[k], t));
            tot.calls += t.calls;
            tot.cyc += t.cyc;
            tot.found += t.found;
            tot.cut += t.cut;
            tot.rep += t.rep;
            tot.rep_cyc += t.rep_cyc;
            tot.rep_found += t.rep_found;
            tot.xrep += t.xrep;
            tot.xrep_cyc += t.xrep_cyc;
            tot.ok += t.ok;
            tot.ok_cyc += t.ok_cyc;
            tot.ok_found += t.ok_found;
            tot.mism += t.mism;
            tot.mism_zone += t.mism_zone;
            tot.mism_line += t.mism_line;
            tot.cut_after_ok += t.cut_after_ok;
            tot.m20 += t.m20;
            tot.m20_cyc += t.m20_cyc;
            tot.dropped += t.dropped;
        }
        out.push(line("all", &tot));
        out.push(format!("qmemo-stats: {} distinct questions; {:.1} s since the first call, tsc {:.3} GHz", s.seen.len(), secs, hz / 1e9));
        out
    }
}
