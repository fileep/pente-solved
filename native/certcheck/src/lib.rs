//! Pente proof certificates (docs/lab/cert-format.md).
//!
//! TRUSTED (the Lean port mirrors these function for function; nothing else can make the checker accept):
//! * `rules` - the game: positions, legal moves, captures, wins (PenteCert/Rules.lean); and `cell_name`, which
//!   names the root in the ACCEPTED line (trusted output, pinned by tests; the line also prints raw cell numbers)
//! * `sym`   - the 8 board symmetries about K10 as cell and direction maps (PenteCert/Sym.lean)
//! * `check` - the certificate checker: items, segments, the file (PenteCert/Check.lean)
//! * `main.rs`'s `check` command path (open, run `check::check_file` in a thread, map the result to the exit code,
//!   print the verdict line: the root by name and by raw cells)
//!
//! UNTRUSTED (tools; a bug here can only make a certificate fail or a report wrong):
//! * `write`  - item encoders and the file writer (the emitter and the tests use them)
//! * `ast`    - parse a certificate into a tree and encode it back (tests, `dump`, `corrupt`)
//! * `census` - the statistics walker behind `certcheck stats` (tolerates holes; never prints ACCEPTED)
//! * `corrupt` - deliberate corruptions (tests, `certcheck corrupt`)
//! * `compact` - drops anchors no REF chain from the root reaches and renumbers REFs (`certcheck compact`, `pente
//!   certify`); its output is checked like any certificate
//! * `sha256` - the digest of the bytes read, for the report
//!
//! The trusted files use no `unsafe`, no hashing, no bit tricks and no code of the engine.
#![forbid(unsafe_code)]

pub mod rules;
pub mod sym;
pub mod check;
pub mod write;
pub mod ast;
pub mod census;
pub mod corrupt;
pub mod compact;
pub mod sha256;

/// Test-only mutants (feature `mutants`): `mutant(k)` is true when the test set `MUTANT` to k. Without the feature
/// it is the constant false and every call folds away. Selected only through this static, never an environment
/// variable.
#[cfg(feature = "mutants")]
pub static MUTANT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

#[cfg(feature = "mutants")]
#[inline(always)]
pub fn mutant(k: u32) -> bool {
    MUTANT.load(std::sync::atomic::Ordering::Relaxed) == k
}

#[cfg(not(feature = "mutants"))]
#[inline(always)]
pub const fn mutant(_k: u32) -> bool {
    false
}

/// What this build is, for the verdict line: crate version, profile, format version, mutants feature, and the git
/// commit when the build set `CERTCHECK_GIT` (optional).
pub fn build_fingerprint() -> String {
    format!(
        "pente-certcheck {} ({}, format v{}{}{})",
        env!("CARGO_PKG_VERSION"),
        if cfg!(debug_assertions) { "debug" } else { "release" },
        check::VERSION,
        option_env!("CERTCHECK_GIT").map(|g| format!(", git {g}")).unwrap_or_default(),
        if cfg!(feature = "mutants") { ", MUTANTS: NOT A CHECKER" } else { "" }
    )
}
