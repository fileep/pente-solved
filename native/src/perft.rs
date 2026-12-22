//! Exhaustive enumeration of the opening tree by ply, merging positions equal up to a board symmetry or reached by
//! another move order. Multi-threaded; the last ply is counted without keeping representatives, so ply 5
//! (about a billion child positions) fits in a few GB.

use crate::board::*;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

#[derive(Clone, Debug)]
pub struct Level {
    pub ply: usize,
    pub classes: u64,
    pub positions: u64,
    pub sequences: u128,
    pub secs: f64,
}

const SHARDS: usize = 256;

pub fn perft(plies: usize, tournament: bool, threads: usize, mut on_level: impl FnMut(&Level)) -> Vec<Level> {
    let t0 = std::time::Instant::now();
    let mut out = vec![Level { ply: 0, classes: 1, positions: 1, sequences: 1, secs: 0.0 }];
    // frontier: representative move list and number of move sequences reaching the class
    let mut frontier: Vec<(Vec<u16>, u128)> = vec![(vec![], 1)];
    for d in 1..=plies {
        let last = d == plies;
        let maps: Vec<Mutex<HashMap<u64, (Vec<u16>, u128, u8)>>> = (0..SHARDS).map(|_| Mutex::new(HashMap::new())).collect();
        let keys: Vec<Mutex<Vec<u64>>> = (0..SHARDS).map(|_| Mutex::new(Vec::new())).collect();
        let sym_keys: Mutex<HashMap<u64, u8>> = Mutex::new(HashMap::new());
        let seq = Mutex::new(0u128);
        let next = AtomicUsize::new(0);
        let fr = &frontier;
        std::thread::scope(|s| {
            for _ in 0..threads.max(1) {
                s.spawn(|| {
                    let mut local: Vec<Vec<u64>> = vec![Vec::new(); SHARDS];
                    let mut lseq: u128 = 0;
                    let mut lsym: Vec<(u64, u8)> = Vec::new();
                    loop {
                        let i = next.fetch_add(64, Ordering::Relaxed);
                        if i >= fr.len() {
                            break;
                        }
                        for (mvs, ways) in &fr[i..(i + 64).min(fr.len())] {
                            let mut pos = Position::new(tournament);
                            for &m in mvs {
                                pos.make(m as usize);
                            }
                            if pos.winner != 0 {
                                continue;
                            }
                            for &c in &tables().onboard {
                                let c = c as usize;
                                if !pos.is_legal(c) {
                                    continue;
                                }
                                pos.make(c);
                                let k = pos.canon_key();
                                let orbit = 8 / pos.keys.iter().filter(|&&x| x == pos.keys[0]).count() as u8;
                                lseq += *ways;
                                let sh = (k >> 56) as usize;
                                if last {
                                    local[sh].push(k);
                                    if orbit < 8 {
                                        lsym.push((k, orbit));
                                    }
                                    if local[sh].len() >= 4096 {
                                        keys[sh].lock().unwrap().append(&mut local[sh]);
                                    }
                                } else {
                                    let mut m = maps[sh].lock().unwrap();
                                    let e = m.entry(k).or_insert_with(|| {
                                        let mut v = mvs.clone();
                                        v.push(c as u16);
                                        (v, 0, orbit)
                                    });
                                    e.1 += *ways;
                                }
                                pos.undo();
                            }
                        }
                    }
                    for (sh, v) in local.iter_mut().enumerate() {
                        if !v.is_empty() {
                            keys[sh].lock().unwrap().append(v);
                        }
                    }
                    *seq.lock().unwrap() += lseq;
                    let mut sk = sym_keys.lock().unwrap();
                    for (k, o) in lsym {
                        sk.insert(k, o);
                    }
                });
            }
        });
        let sequences = seq.into_inner().unwrap();
        let (classes, positions);
        if last {
            let cls = AtomicU64::new(0);
            let shards = keys;
            let next = AtomicUsize::new(0);
            std::thread::scope(|s| {
                for _ in 0..threads.max(1) {
                    s.spawn(|| {
                        loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            if i >= SHARDS {
                                break;
                            }
                            let mut v = std::mem::take(&mut *shards[i].lock().unwrap());
                            v.sort_unstable();
                            v.dedup();
                            cls.fetch_add(v.len() as u64, Ordering::Relaxed);
                        }
                    });
                }
            });
            classes = cls.into_inner();
            let sk = sym_keys.into_inner().unwrap();
            positions = 8 * classes - sk.values().map(|&o| 8 - o as u64).sum::<u64>();
            frontier = Vec::new();
        } else {
            let mut fr2 = Vec::new();
            let mut pcount = 0u64;
            for m in maps {
                for (_, (v, w, o)) in m.into_inner().unwrap() {
                    pcount += o as u64;
                    fr2.push((v, w));
                }
            }
            fr2.sort();
            classes = fr2.len() as u64;
            positions = pcount;
            frontier = fr2;
        }
        let lv = Level { ply: d, classes, positions, sequences, secs: t0.elapsed().as_secs_f64() };
        on_level(&lv);
        out.push(lv);
    }
    out
}
