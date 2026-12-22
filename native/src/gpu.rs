//! NVIDIA GPU playouts (kernels/rollout.cu, compiled with NVRTC at start-up). Finds NVRTC the way the Accordion
//! Solitaire solver does: on PATH, in `PENTE_NVRTC_DIR`, or in a `.tools/cuda-nvrtc-*` folder in this directory, the
//! executable's, or above them (including ../Accordion Solitaire/.tools).

use crate::board::*;
use crate::rollout::pattern_tables;
use cudarc::driver::{CudaContext, CudaFunction, CudaSlice, CudaStream, LaunchConfig, PushKernelArg};
use cudarc::nvrtc::{CompileOptions, compile_ptx_with_opts};
use std::sync::Arc;

const SOURCE: &str = include_str!("../kernels/rollout.cu");
pub const MAXM: usize = 64;
const WARPS: u32 = 1;
const BLOCK: u32 = WARPS * 32;

fn nvrtc_dirs() -> Vec<std::path::PathBuf> {
    let mut out = Vec::new();
    if let Some(d) = std::env::var_os("PENTE_NVRTC_DIR") {
        out.push(std::path::PathBuf::from(d));
    }
    let starts = [std::env::current_dir().ok(), std::env::current_exe().ok()];
    for s in starts.iter().flatten() {
        for dir in s.ancestors() {
            for tools in [dir.join(".tools"), dir.join("Accordion Solitaire").join(".tools")] {
                if let Ok(rd) = std::fs::read_dir(&tools) {
                    for e in rd.flatten() {
                        if e.file_name().to_string_lossy().starts_with("cuda-nvrtc") {
                            out.push(e.path().join("nvidia/cuda_nvrtc/bin"));
                        }
                    }
                }
            }
        }
    }
    out.retain(|p| p.is_dir());
    out
}

fn add_nvrtc_to_path() {
    // SAFETY: probing for the library only loads and unloads it.
    if unsafe { cudarc::nvrtc::sys::is_culib_present() } {
        return;
    }
    let mut paths = nvrtc_dirs();
    paths.extend(std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()));
    if let Ok(p) = std::env::join_paths(paths) {
        // SAFETY: single-threaded at start-up.
        unsafe { std::env::set_var("PATH", p) };
    }
}

pub struct Gpu {
    pub name: String,
    stream: Arc<CudaStream>,
    func: CudaFunction,
    line: CudaSlice<i32>,
    caps: CudaSlice<u32>,
    pub sms: u32,
}

fn e<E: std::fmt::Debug>(x: E) -> String {
    format!("{x:?}")
}

impl Gpu {
    pub fn new() -> Result<Gpu, String> {
        // SAFETY: probing for the driver library.
        if !unsafe { cudarc::driver::sys::is_culib_present() } {
            return Err("no NVIDIA driver".into());
        }
        add_nvrtc_to_path();
        // SAFETY: as above.
        if !unsafe { cudarc::nvrtc::sys::is_culib_present() } {
            return Err("NVRTC not found (set PENTE_NVRTC_DIR, or fetch it as the Accordion Solitaire project's tools/get-nvrtc does)".into());
        }
        let ctx = CudaContext::new(0).map_err(e)?;
        ctx.set_blocking_synchronize().map_err(e)?;
        use cudarc::driver::sys::CUdevice_attribute as A;
        let major = ctx.attribute(A::CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR).map_err(e)?;
        let minor = ctx.attribute(A::CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR).map_err(e)?;
        let sms = ctx.attribute(A::CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT).map_err(e)? as u32;
        let arch: &'static str = Box::leak(format!("compute_{major}{minor}").into_boxed_str());
        let ptx = compile_ptx_with_opts(SOURCE, CompileOptions { arch: Some(arch), options: vec!["-use_fast_math".into()], ..Default::default() })
            .map_err(|x| format!("kernel compile: {x:?}"))?;
        if let Some(p) = std::env::var_os("PENTE_DUMP_PTX") {
            let _ = std::fs::write(p, ptx.to_src());
        }
        let module = ctx.load_module(ptx).map_err(e)?;
        let func = module.load_function("rollouts").map_err(e)?;
        let stream = ctx.default_stream();
        let (lt, ct) = pattern_tables();
        let line = stream.clone_htod(&lt).map_err(e)?;
        let caps = stream.clone_htod(&ct).map_err(e)?;
        Ok(Gpu { name: ctx.name().unwrap_or_default(), stream, func, line, caps, sms })
    }

    /// Registers per thread and resident blocks (of 4 warps) per multiprocessor for the playout kernel.
    pub fn occupancy(&self) -> (i32, u32) {
        let regs = self.func.num_regs().unwrap_or(-1);
        let blocks = self.func.occupancy_max_active_blocks_per_multiprocessor(BLOCK, 0, None).unwrap_or(0);
        (regs, blocks)
    }

    /// `per_pos` playouts from each position (move lists from the empty board). Returns per position
    /// [draws, P1 wins, P2 wins] and the total plies played.
    pub fn rollouts(&self, positions: &[Vec<usize>], per_pos: usize, seed: u64, sharp: f32, max_plies: i32, tournament: bool) -> Result<(Vec<[u32; 3]>, u64), String> {
        let npos = positions.len();
        let mut mv = vec![0u16; npos * MAXM];
        let mut nm = vec![0i32; npos];
        for (i, p) in positions.iter().enumerate() {
            assert!(p.len() <= MAXM);
            for (k, &m) in p.iter().enumerate() {
                mv[i * MAXM + k] = m as u16;
            }
            nm[i] = p.len() as i32;
        }
        self.launch(&mv, &nm, MAXM, per_pos, seed, None, sharp, max_plies, tournament)
    }

    /// `per_pos` playouts from each position, given as a list in the kernel's format (`encode_position`), game j
    /// of position i seeded by `seeds[i]` and j alone: a position's results do not depend on the rest of the
    /// batch. Returns per position [draws, P1 wins, P2 wins] and the total plies played.
    pub fn rollouts_seeded(&self, lists: &[Vec<u16>], per_pos: usize, seeds: &[u64], sharp: f32, max_plies: i32, tournament: bool) -> Result<(Vec<[u32; 3]>, u64), String> {
        assert_eq!(lists.len(), seeds.len());
        let maxm = lists.iter().map(|l| l.len()).max().unwrap_or(1).max(1);
        let mut mv = vec![0u16; lists.len() * maxm];
        let mut nm = vec![0i32; lists.len()];
        for (i, p) in lists.iter().enumerate() {
            mv[i * maxm..i * maxm + p.len()].copy_from_slice(p);
            nm[i] = p.len() as i32;
        }
        self.launch(&mv, &nm, maxm, per_pos, 0, Some(seeds), sharp, max_plies, tournament)
    }

    #[allow(clippy::too_many_arguments)]
    fn launch(&self, mv: &[u16], nm: &[i32], maxm: usize, per_pos: usize, seed: u64, seeds: Option<&[u64]>, sharp: f32, max_plies: i32, tournament: bool) -> Result<(Vec<[u32; 3]>, u64), String> {
        let npos = nm.len();
        let s = &self.stream;
        let dm = s.clone_htod(mv).map_err(e)?;
        let dn = s.clone_htod(nm).map_err(e)?;
        let ds = s.clone_htod(seeds.unwrap_or(&[0u64])).map_err(e)?;
        let mut res = s.alloc_zeros::<u32>(npos * 3).map_err(e)?;
        let mut plies = s.alloc_zeros::<u64>(1).map_err(e)?;
        let total = (npos * per_pos) as u32;
        let cfg = LaunchConfig { grid_dim: (total.div_ceil(WARPS), 1, 1), block_dim: (BLOCK, 1, 1), shared_mem_bytes: 0 };
        let (maxm, np, pp, tour, seeded) = (maxm as i32, npos as i32, per_pos as i32, tournament as i32, seeds.is_some() as i32);
        let mut l = s.launch_builder(&self.func);
        l.arg(&dm).arg(&dn).arg(&maxm).arg(&np).arg(&pp).arg(&self.line).arg(&self.caps).arg(&seed).arg(&sharp).arg(&max_plies).arg(&tour).arg(&mut res).arg(&mut plies).arg(&ds).arg(&seeded);
        // SAFETY: argument types match the kernel's signature.
        unsafe { l.launch(cfg) }.map_err(e)?;
        let r = s.clone_dtoh(&res).map_err(e)?;
        let p = s.clone_dtoh(&plies).map_err(e)?;
        Ok((r.chunks(3).map(|c| [c[0], c[1], c[2]]).collect(), p[0]))
    }
}

/// A position in the kernel's list format: the moves from the empty board when there are at most two (the
/// tournament rule reads the second), else set-up entries (every stone, then side to move and capture counts,
/// then the move count). Unlike a move list this also gives positions reached by a pass (`flip_side`).
pub fn encode_position(pos: &Position) -> Vec<u16> {
    if pos.move_count <= 2 && pos.captures == [0; 3] && pos.n_stones == pos.move_count && pos.to_move == if pos.move_count % 2 == 0 { 1 } else { 2 } {
        return pos.moves().iter().map(|&c| c as u16).collect();
    }
    let mut v: Vec<u16> = Vec::with_capacity(pos.n_stones + 2);
    for &c in &pos.stones[..pos.n_stones] {
        let s = pos.board[c as usize] as u16;
        v.push(if s == 1 { 0x9000 } else { 0xA000 } | c);
    }
    // a position past the end of the game is never ranked; counts past 4 would not fit
    let k = |p: usize| (pos.captures[p] as u16).min(15);
    v.push(0xC000 | (pos.to_move as u16) << 8 | k(1) << 4 | k(2));
    v.push(0xD000 | (pos.move_count as u16).min(0xFFF));
    v
}

pub fn cell_list(moves: &[usize]) -> String {
    moves.iter().map(|&c| cell_name(c)).collect::<Vec<_>>().join(" ")
}
