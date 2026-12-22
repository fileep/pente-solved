//! WebAssembly exports for the browser (js/wasm-engine.js). Plain C ABI, no bindings generator: the page passes
//! move lists through `pente_buf`, and results come back as JSON text (`pente_out`, `pente_out_len`), except the
//! game tree, whose node array the page reads in place (`tree_ptr`, 40-byte `tree::Node` records).
use crate::board::*;
use crate::play::*;
use crate::search::*;
use crate::threat::{Vcf, Vct};
use crate::tree::*;
use std::cell::RefCell;

thread_local! {
    static BUF: RefCell<Vec<u16>> = RefCell::new(vec![0; 1024]);
    static OUT: RefCell<String> = const { RefCell::new(String::new()) };
    static SEARCHER: RefCell<Option<Searcher>> = const { RefCell::new(None) };
    static TREE: RefCell<Option<Tree>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
pub extern "C" fn pente_buf() -> *mut u16 {
    BUF.with(|b| b.borrow_mut().as_mut_ptr())
}
#[unsafe(no_mangle)]
pub extern "C" fn pente_out() -> *const u8 {
    OUT.with(|o| o.borrow().as_ptr())
}
#[unsafe(no_mangle)]
pub extern "C" fn pente_out_len() -> usize {
    OUT.with(|o| o.borrow().len())
}

fn moves(n: usize) -> Vec<usize> {
    BUF.with(|b| b.borrow()[..n].iter().map(|&x| x as usize).collect())
}
fn out(s: String) -> usize {
    let n = s.len();
    OUT.with(|o| *o.borrow_mut() = s);
    n
}
fn with_searcher<R>(f: impl FnOnce(&mut Searcher) -> R) -> R {
    SEARCHER.with(|s| {
        let mut s = s.borrow_mut();
        if s.is_none() {
            *s = Some(Searcher::new(20));
        }
        f(s.as_mut().unwrap())
    })
}
fn list(v: &[usize]) -> String {
    format!("[{}]", v.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(","))
}
fn err(e: String) -> usize {
    out(format!("{{\"error\":{e:?}}}"))
}

/// Search the position after `n` moves in the buffer. Returns the JSON length.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn pente_search(n: usize, tournament: u32, max_nodes: f64, max_depth: i32, beam: u32, multi_pv: u32, q_max: i32, all_moves: u32, lmr: u32, time_ms: f64) -> usize {
    let mv = moves(n);
    let mut pos = match Position::from_moves(&mv, tournament != 0) {
        Ok(p) => p,
        Err(e) => return err(e),
    };
    if pos.winner != 0 {
        return out("{\"mv\":-1,\"score\":0,\"depth\":0,\"nodes\":0,\"ms\":0,\"lines\":[],\"all\":[]}".into());
    }
    let o = Opts {
        max_depth: if max_depth > 0 { max_depth } else { 64 },
        max_nodes: if max_nodes > 0.0 { max_nodes as u64 } else { u64::MAX },
        time_ms: time_ms as u64,
        beam: beam as usize,
        min_beam: (beam as usize).min(6),
        multi_pv: multi_pv.max(1) as usize,
        q_max,
        all_moves: all_moves != 0,
        lmr: lmr != 0,
        ..Default::default()
    };
    let r = with_searcher(|s| s.search(&mut pos, &o));
    let lines: Vec<String> = r.lines.iter().map(|l| format!("{{\"mv\":{},\"score\":{},\"pv\":{}}}", l.mv, l.score, list(&l.pv))).collect();
    let all: Vec<String> = r.all.iter().map(|&(m, s)| format!("[{m},{s}]")).collect();
    out(format!(
        "{{\"mv\":{},\"score\":{},\"depth\":{},\"nodes\":{},\"ms\":{},\"lines\":[{}],\"all\":[{}]}}",
        r.mv.map(|m| m as i64).unwrap_or(-1),
        r.score,
        r.depth,
        r.nodes,
        r.ms,
        lines.join(","),
        all.join(",")
    ))
}

/// A level's move (1..20), seeded.
#[unsafe(no_mangle)]
pub extern "C" fn pente_choose(n: usize, tournament: u32, level: u32, seed: f64) -> usize {
    let mv = moves(n);
    let mut pos = match Position::from_moves(&mv, tournament != 0) {
        Ok(p) => p,
        Err(e) => return err(e),
    };
    let mut rng = Rng(seed as u64 | 1);
    let c = with_searcher(|s| choose(s, &mut pos, &Player::Level(level as usize), &mut rng));
    out(format!("{{\"mv\":{},\"score\":{},\"reason\":\"{}\",\"depth\":{},\"nodes\":{},\"pv\":{}}}", c.mv, c.score, c.reason, c.depth, c.nodes, list(&c.pv)))
}

/// VCF (a proof) and, with vct_depth > 0 when VCF fails, VCT.
#[unsafe(no_mangle)]
pub extern "C" fn pente_threats(n: usize, tournament: u32, vcf_depth: i32, nodes: f64, vct_depth: i32) -> usize {
    let mv = moves(n);
    let mut pos = match Position::from_moves(&mv, tournament != 0) {
        Ok(p) => p,
        Err(e) => return err(e),
    };
    let mut v = Vcf::new(nodes as u64);
    let r = v.solve(&mut pos, vcf_depth);
    let mut s = format!("{{\"vcf\":{},\"vcfNodes\":{}", r.as_ref().map(|l| list(l)).unwrap_or("null".into()), v.nodes);
    if vct_depth > 0 && r.is_none() {
        let mut t = Vct::new(nodes as u64);
        let r2 = t.solve(&mut pos, vct_depth);
        s += &format!(",\"vct\":{},\"vctNodes\":{}", r2.as_ref().map(|l| list(l)).unwrap_or("null".into()), t.nodes);
    }
    s += "}";
    out(s)
}

/// Starts a tree at the position after `n` moves. Returns 1, or 0 with an error in the output.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn tree_new(n: usize, tournament: u32, width: u32, root_width: u32, probe_depth: i32, probe_nodes: f64, max_depth: u32, c: f64) -> u32 {
    let mv = moves(n);
    let o = TreeOpts { width: width as usize, root_width: root_width as usize, probe_depth, probe_nodes: probe_nodes as u64, max_depth: max_depth as u16, c, ..Default::default() };
    match Tree::new(&mv, tournament != 0, o) {
        Ok(t) => {
            TREE.with(|x| *x.borrow_mut() = Some(t));
            1
        }
        Err(e) => {
            err(e);
            0
        }
    }
}
fn with_tree<R>(f: impl FnOnce(&mut Tree) -> R, d: R) -> R {
    TREE.with(|t| match t.borrow_mut().as_mut() {
        Some(t) => f(t),
        None => d,
    })
}
/// Grows the tree by up to `n` expansions or `ms` milliseconds. Returns expansions made.
#[unsafe(no_mangle)]
pub extern "C" fn tree_grow(n: u32, ms: f64) -> u32 {
    let t0 = crate::clock::now_ms();
    with_tree(
        |t| {
            let mut k = 0;
            let mut misses = 0;
            while k < n && crate::clock::now_ms() - t0 < ms {
                if t.grow() {
                    k += 1;
                    misses = 0;
                } else {
                    if t.exhausted() {
                        break;
                    }
                    misses += 1;
                    if misses > 64 {
                        break;
                    }
                }
            }
            k
        },
        0,
    )
}
#[unsafe(no_mangle)]
pub extern "C" fn tree_ptr() -> *const Node {
    with_tree(|t| t.nodes.as_ptr(), std::ptr::null())
}
#[unsafe(no_mangle)]
pub extern "C" fn tree_len() -> usize {
    with_tree(|t| t.nodes.len(), 0)
}
#[unsafe(no_mangle)]
pub extern "C" fn tree_engine_nodes() -> f64 {
    with_tree(|t| t.engine_nodes as f64, 0.0)
}
#[unsafe(no_mangle)]
pub extern "C" fn tree_expand(i: u32, width: u32) {
    with_tree(|t| t.expand_now(i, width as usize), ())
}
/// The child of node i reached by `mv`, added when missing; -1 if illegal.
#[unsafe(no_mangle)]
pub extern "C" fn tree_child(i: u32, mv: u32) -> i32 {
    with_tree(|t| t.child_by_move(i, mv as usize).map(|x| x as i32).unwrap_or(-1), -1)
}
/// Changes the depth limit, exploration constant and width while the tree grows.
#[unsafe(no_mangle)]
pub extern "C" fn tree_set(max_depth: u32, c: f64, width: u32) {
    with_tree(
        |t| {
            t.o.max_depth = max_depth as u16;
            t.o.c = c;
            t.o.width = width as usize;
            for n in t.nodes.iter_mut() {
                n.flags &= !F_DONE;
            }
        },
        (),
    )
}
/// Grows below node i only (0: the whole tree).
#[unsafe(no_mangle)]
pub extern "C" fn tree_focus(i: u32) {
    with_tree(
        |t| {
            t.focus = i;
            for n in t.nodes.iter_mut() {
                n.flags &= !F_DONE;
            }
        },
        (),
    )
}

#[unsafe(no_mangle)]
pub extern "C" fn pente_bench(nodes: f64) -> usize {
    let mv: Vec<usize> = "K10 L11 K13 M12 J11 L9 L12 N13 M10".split(' ').map(|x| parse_cell(x).unwrap()).collect();
    let mut pos = Position::from_moves(&mv, true).unwrap();
    let o = Opts { max_nodes: nodes as u64, ..Default::default() };
    let r = with_searcher(|s| {
        s.tt.clear();
        s.search(&mut pos, &o)
    });
    out(format!("{{\"nodes\":{},\"ms\":{}}}", r.nodes, r.ms))
}

thread_local! {
    static BLOB: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}
/// A buffer of `n` bytes for the page to write a compact tree into.
#[unsafe(no_mangle)]
pub extern "C" fn pente_blob(n: usize) -> *mut u8 {
    BLOB.with(|b| {
        let mut b = b.borrow_mut();
        b.clear();
        b.resize(n, 0);
        b.as_mut_ptr()
    })
}
/// Loads the compact tree in the blob, rooted at the `n` moves in the move buffer.
#[unsafe(no_mangle)]
pub extern "C" fn tree_load(n: usize, tournament: u32, width: u32, probe_depth: i32, probe_nodes: f64, max_depth: u32) -> u32 {
    let mv = moves(n);
    let o = TreeOpts { width: width as usize, probe_depth, probe_nodes: probe_nodes as u64, max_depth: max_depth as u16, ..Default::default() };
    let r = BLOB.with(|b| Tree::from_compact(&mv, tournament != 0, o, &b.borrow()));
    match r {
        Ok(t) => {
            TREE.with(|x| *x.borrow_mut() = Some(t));
            1
        }
        Err(e) => {
            err(e);
            0
        }
    }
}

/// State after the `n` moves (for the cross-engine tests): canonical key, captures, winner, legal move count.
#[unsafe(no_mangle)]
pub extern "C" fn pente_state(n: usize, tournament: u32) -> usize {
    let mv = moves(n);
    let mut p = Position::new(tournament != 0);
    for m in mv {
        if p.why_illegal(m).is_some() {
            return err(format!("illegal {}", cell_name(m)));
        }
        p.make(m);
    }
    let legal = p.legal_moves().len();
    out(format!(
        "{{\"key\":\"{:016x}\",\"c1\":{},\"c2\":{},\"winner\":{},\"legal\":{},\"n4a\":{},\"n4b\":{}}}",
        p.canon_key(),
        p.captures[1],
        p.captures[2],
        p.winner,
        legal,
        p.n4(1),
        p.n4(2)
    ))
}
