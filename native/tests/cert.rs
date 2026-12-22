//! The certificate framework against the engine (one test crate, to link the engine once): the differential rules
//! test (`rules`), the independent re-checker (`recheck`) and the end-to-end emitter tests (`e2e`).
//!
//! cargo test --offline --release --test cert -- --test-threads=1 --nocapture
#![cfg(feature = "certify")]
#[path = "cert/recheck.rs"]
mod recheck;
#[path = "cert/rules.rs"]
mod rules;
#[path = "cert/e2e.rs"]
mod e2e;
