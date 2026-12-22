//! Milliseconds since start-up (performance.now() in the browser).
#[cfg(not(target_arch = "wasm32"))]
pub fn now_ms() -> f64 {
    static START: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
    START.get_or_init(std::time::Instant::now).elapsed().as_secs_f64() * 1000.0
}
#[cfg(target_arch = "wasm32")]
#[link(wasm_import_module = "env")]
unsafe extern "C" {
    fn js_now() -> f64;
}
#[cfg(target_arch = "wasm32")]
pub fn now_ms() -> f64 {
    // SAFETY: an imported pure function
    unsafe { js_now() }
}
