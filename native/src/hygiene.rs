//! Hygiene (R0, docs/lab/assumptions-proof-plan.md section 5): a proof made under exploration assumptions must
//! never pass silently as a strict (real-board) proof.
//!
//! * **Mode tag.** Every proofs file the engine writes records the run's infinite-board mode in its format 3
//!   header (bytes 14-15, `head[6..8]`, a u16 under the checksum; zero in every file written before this change),
//!   and so does every tree file (`mode` line) and `.meta` sidecar (informational). Bit `TAGGED` is always set, so
//!   a new strict file (`0x0001`) differs from a legacy untagged one (`0x0000`). The other bits name the
//!   assumptions (`mode_of`): A1 `--near` (`NEAR`, and `NEAR_ALL` without `--near-quiet`), A1b `--near-last` with
//!   `--near` (`NEAR_LAST`), A2/A3 `--lattice-sym` (`LATTICE`, and `LATTICE_KEYS` without
//!   `--lattice-merge-only`: the table keys are lattice-canonical), A9 `--box` (`BOX`), A1c `--near-p1`
//!   (`NEAR_P1`: sound, tagged conservatively), and two taint marks: `UNTAGGED_INPUT` (the table loaded an untagged
//!   file no reviewed whitelist established as strict) and `ADHOC_WHITELIST` (it loaded a file only an ad hoc
//!   `--strict-whitelist` listed). The saved tag is the union (taint) of the run's own mode and the assumption bits
//!   of every file it loaded (`Table::taint`), as the proof epoch drops to 0 once a file of another epoch is
//!   loaded. `LATTICE_KEYS` is the key family of the table that wrote the file, a property of the run, never
//!   taint: a loaded file or tree brings its `LATTICE` bit (the assumption), not its key family (`Admit::bits`).
//!   `proofs-diff` carries the input's tag, plus its tagged bases' assumption bits.
//! * **Default deny.** A run with no infinite-board option (`run_mode() == 0`) refuses, at every load into a
//!   table (`Table::load_proofs_with`, `load_proofs_legacy`) and at a `dfpn-tree --resume` of a tree file, any
//!   input tagged with assumption bits, and any untagged input whose SHA-256 is not on the strict whitelist
//!   (native/strict-whitelist.txt: found next to an ancestor of the exe's directory, then of the current
//!   directory; `--strict-whitelist FILE` names another list, whose admissions taint with `ADHOC_WHITELIST`).
//!   `--allow-nonstrict-inputs` loads such an input anyway and taints the run's files. Tags with unknown or
//!   reserved bits are refused by every run. Keys (rule K): a tagged proofs file whose key family
//!   (`LATTICE_KEYS`) differs from the run's is refused whatever the gate, since its records would name other
//!   positions. Runs with infinite-board options load anything (their outputs are non-strict anyway). The gate is
//!   installed by `main` (`init`); library and test code without it get no deny, but the taint still applies.
//! * **Checkers.** `dfpn-tree --verify` (with `--unfold-proofs`, `--sample-walks`, `--only-file`) refuses every
//!   infinite-board option (`refuse_ib_flags`): `ib::get` reads the process's command line, so a checker would
//!   check under the same assumptions. Every future confirming command (a certify) must call `refuse_ib_flags`
//!   first; `Tree::verify_at` and `Unfold::new` assert it in release builds too.
//! * **Move cache.** `ib::mc_salt` folds the options into `Dfpn`'s move-cache keys (0 in strict runs).
//! * **Duplicate flags.** `main` warns on stderr about every flag given more than once (`duplicate_flag_warnings`):
//!   every option reads its first occurrence, which stays so.
//!
//! What a whitelist entry asserts: the run that wrote the file, and every file that run loaded (seeds, its own
//! resumed file and tree), used no infinite-board option. It says nothing about A6 (zones), B14, I6 (mixed
//! binaries) or A8 (key collisions), which still apply.
use std::collections::HashSet;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};

/// set in every tag the engine writes (a tag of 0 is a legacy, untagged file)
pub const TAGGED: u16 = 0x0001;
/// A1: `--near D` (D > 0)
pub const NEAR: u16 = 0x0002;
/// `--near` without `--near-quiet`: replies dropped at forced and zone nodes too
pub const NEAR_ALL: u16 = 0x0004;
/// A1b: `--near-last K` with `--near`
pub const NEAR_LAST: u16 = 0x0008;
/// A2/A3: `--lattice-sym`
pub const LATTICE: u16 = 0x0010;
/// `--lattice-sym` without `--lattice-merge-only`: lattice-canonical table keys
pub const LATTICE_KEYS: u16 = 0x0020;
/// A9: `--box W` (W > 0)
pub const BOX: u16 = 0x0040;
/// A1c: `--near-p1 D` (sound: an attacker restriction; tagged conservatively)
pub const NEAR_P1: u16 = 0x0080;
/// taint: an untagged input that no reviewed whitelist established as strict was loaded
pub const UNTAGGED_INPUT: u16 = 0x0100;
/// taint: an untagged input admitted only by an ad hoc whitelist (`--strict-whitelist FILE`) was loaded
pub const ADHOC_WHITELIST: u16 = 0x0200;
/// every bit that makes a tag non-strict
pub const ASSUMED: u16 = 0x03FE;
/// every bit this build knows (the others are reserved and refused)
pub const KNOWN: u16 = 0x03FF;

const NAMES: [(u16, &str); 9] = [
    (NEAR, "near"),
    (NEAR_ALL, "near-all"),
    (NEAR_LAST, "near-last"),
    (LATTICE, "lattice"),
    (LATTICE_KEYS, "lattice-keys"),
    (BOX, "box"),
    (NEAR_P1, "near-p1"),
    (UNTAGGED_INPUT, "untagged-input"),
    (ADHOC_WHITELIST, "adhoc-whitelist"),
];

/// The tag bits of the infinite-board options `o` (no `TAGGED`): nonzero exactly when `o.active()`. The tuning
/// flags (`--near-quiet` alone, `--near-seed`, `--near-seed-full`, `--keep-counters`, `--lattice-plies`,
/// `--lattice-rep-centre`, `--lattice-census`, `--ib-profile`, `--box-p2`) add no bit: alone they change nothing.
pub fn mode_of(o: &crate::ib::IbOpts) -> u16 {
    let mut m = 0;
    if o.near > 0 {
        m |= NEAR;
        if !o.near_quiet {
            m |= NEAR_ALL;
        }
        if o.near_last > 0 {
            m |= NEAR_LAST;
        }
    }
    if o.lattice {
        m |= LATTICE;
        if !o.merge_only {
            m |= LATTICE_KEYS;
        }
    }
    if o.box_w > 0 {
        m |= BOX;
    }
    if o.near_p1 > 0 {
        m |= NEAR_P1;
    }
    m
}

/// This process's infinite-board mode (`mode_of(&ib::get())`).
pub fn run_mode() -> u16 {
    mode_of(&crate::ib::get())
}

/// Whether this build reads tag `t`: untagged (0), or `TAGGED` with known bits only, and `LATTICE_KEYS` only with
/// `LATTICE` (as `mode_of` writes them: a key family without the lattice assumption is no tag this engine makes).
pub fn tag_known(t: u16) -> bool {
    t == 0 || (t & TAGGED != 0 && t & !KNOWN == 0 && (t & LATTICE_KEYS == 0 || t & LATTICE != 0))
}

/// The names of the bits of `t` (comma-separated, in bit order; empty for none).
pub fn names(t: u16) -> String {
    NAMES.iter().filter(|(b, _)| t & b != 0).map(|(_, n)| *n).collect::<Vec<_>>().join(",")
}

/// A tag as one token and its meaning: `0x0013 near,lattice`, `0x0001 strict`, `0x0000 untagged`.
pub fn mode_line(t: u16) -> String {
    let what = if t == 0 {
        "untagged".to_string()
    } else if t & ASSUMED == 0 {
        "strict".to_string()
    } else {
        names(t & ASSUMED)
    };
    format!("0x{t:04x} {what}")
}

/// A file's mode for messages: "untagged (mode unknown)", "strict" or "non-strict (near, lattice)".
pub fn mode_text(t: Option<u16>) -> String {
    match t {
        None | Some(0) => "untagged (mode unknown)".to_string(),
        Some(t) if t & ASSUMED == 0 => "strict".to_string(),
        Some(t) => format!("non-strict ({})", names(t & ASSUMED).replace(',', ", ")),
    }
}

/// The tag of a `mode` line's rest (`0x0013 near,lattice`): the hex token rules; it must be a tag this build
/// writes (nonzero, `TAGGED`, known bits).
pub fn parse_mode_line(rest: &str) -> Option<u16> {
    let tok = rest.split_whitespace().next()?;
    let h = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X"))?;
    let t = u16::from_str_radix(h, 16).ok()?;
    (t != 0 && tag_known(t)).then_some(t)
}

// ---------------------------------------------------------------------------------------------------------------
// The strict whitelist.

/// The strict whitelist: SHA-256 digests of untagged (legacy) files whose runs are known to have used no
/// infinite-board option. Lines `<sha256>  <path>  <note>`: '#' comments and blank lines skipped; the digest is 64
/// hex digits (any case; one leading '\' as `sha256sum` writes for an escaped name is dropped); the path (from the
/// repo root, no spaces; a leading '*', `sha256sum -b`'s mark, is dropped) and the note are documentation, the
/// engine matches the digest only. A digest may appear more than once (byte-identical files).
#[derive(Clone, Debug)]
pub struct Whitelist {
    pub path: String,
    /// the SHA-256 of the whitelist file itself (logged, and written to `.meta` files of runs it admitted inputs to)
    pub sha: [u8; 32],
    entries: HashSet<[u8; 32]>,
    /// data lines read
    pub lines: usize,
    /// given by `--strict-whitelist` (not the repo's reviewed list): the files it admits taint with
    /// `ADHOC_WHITELIST`
    pub adhoc: bool,
}

impl Whitelist {
    /// Parses a whitelist's text (`path` for messages).
    pub fn parse(text: &str, path: &str, adhoc: bool) -> Result<Whitelist, String> {
        let text = text.strip_prefix('\u{feff}').unwrap_or(text);
        let mut entries = HashSet::new();
        let mut lines = 0;
        for (i, l) in text.lines().enumerate() {
            let l = l.trim();
            if l.is_empty() || l.starts_with('#') {
                continue;
            }
            let bad = |why: &str| format!("{path} line {}: expected \"<sha256>  <path>  <note>\": {why}: {l}", i + 1);
            let mut it = l.split_whitespace();
            let h = it.next().unwrap_or("");
            let h = h.strip_prefix('\\').unwrap_or(h);
            let d = crate::sha256::parse_hex(h).ok_or_else(|| bad("the first field is not 64 hex digits"))?;
            let p = it.next().map(|p| p.strip_prefix('*').unwrap_or(p)).unwrap_or("");
            if p.is_empty() {
                return Err(bad("no path"));
            }
            entries.insert(d);
            lines += 1;
        }
        Ok(Whitelist { path: path.to_string(), sha: crate::sha256::digest(text.as_bytes()), entries, lines, adhoc })
    }
    /// Reads and parses the whitelist at `path` (its digest is that of the file's bytes).
    pub fn load(path: &str, adhoc: bool) -> Result<Whitelist, String> {
        let b = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let s = String::from_utf8(b.clone()).map_err(|_| format!("{path}: not UTF-8 text"))?;
        let mut w = Whitelist::parse(&s, path, adhoc)?;
        w.sha = crate::sha256::digest(&b);
        Ok(w)
    }
    pub fn contains(&self, d: &[u8; 32]) -> bool {
        self.entries.contains(d)
    }
    /// distinct digests listed
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/// The reviewed whitelist: the first `A/native/strict-whitelist.txt` that exists, for A the exe's directory and
/// its ancestors, then the current directory and its ancestors (works from native/target*/release, from
/// data/lab-bin, and from the repo or native/ as the working directory).
pub fn default_whitelist_path() -> Option<String> {
    let mut starts = Vec::new();
    if let Ok(e) = std::env::current_exe() {
        if let Some(d) = e.parent() {
            starts.push(d.to_path_buf());
        }
    }
    if let Ok(d) = std::env::current_dir() {
        starts.push(d);
    }
    for s in starts {
        for a in s.ancestors() {
            let p = a.join("native").join("strict-whitelist.txt");
            if p.is_file() {
                return Some(p.to_string_lossy().into_owned());
            }
        }
    }
    None
}

fn same_file(a: &str, b: &str) -> bool {
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The gate.

/// The process's load gate: `--allow-nonstrict-inputs`, and the strict whitelist (read on first use).
pub struct Gate {
    pub allow: bool,
    wl_arg: Option<String>,
    wl: OnceLock<Result<Whitelist, String>>,
    /// an input was admitted by the whitelist (the `.meta` files then name it)
    used: AtomicBool,
}

impl Gate {
    /// `allow`: `--allow-nonstrict-inputs`; `wl_arg`: `--strict-whitelist FILE` (None: the reviewed list,
    /// `default_whitelist_path`).
    pub fn new(allow: bool, wl_arg: Option<String>) -> Gate {
        Gate { allow, wl_arg, wl: OnceLock::new(), used: AtomicBool::new(false) }
    }
    /// A gate with a given whitelist (tests).
    pub fn with_whitelist(allow: bool, wl: Result<Whitelist, String>) -> Gate {
        let g = Gate::new(allow, None);
        let _ = g.wl.set(wl);
        g
    }
    /// The whitelist, read on first use (and logged once on stderr).
    pub fn whitelist(&self) -> &Result<Whitelist, String> {
        self.wl.get_or_init(|| {
            let r = match &self.wl_arg {
                Some(p) => {
                    let adhoc = default_whitelist_path().is_none_or(|d| !same_file(p, &d));
                    Whitelist::load(p, adhoc)
                }
                None => match default_whitelist_path() {
                    Some(p) => Whitelist::load(&p, false),
                    None => Err("no strict whitelist found (native/strict-whitelist.txt under an ancestor of the exe's directory or of the current directory): give --strict-whitelist FILE".to_string()),
                },
            };
            match &r {
                Ok(w) => eprintln!(
                    "strict whitelist: {} (sha256 {}, {} files){}",
                    w.path,
                    crate::sha256::hex(&w.sha),
                    w.len(),
                    if w.adhoc { "; an ad hoc list (--strict-whitelist): the files it admits taint this run's files with adhoc-whitelist" } else { "" }
                ),
                Err(e) => eprintln!("strict whitelist: {e}"),
            }
            r
        })
    }
    /// The whitelist that admitted inputs to this process, if any did: "<sha256> <path>".
    pub fn used_note(&self) -> Option<String> {
        if !self.used.load(Relaxed) {
            return None;
        }
        self.whitelist().as_ref().ok().map(|w| format!("{} {}{}", crate::sha256::hex(&w.sha), w.path, if w.adhoc { " (ad hoc)" } else { "" }))
    }
}

static GATE: OnceLock<Gate> = OnceLock::new();

/// Installs the process's gate (`main`): `--allow-nonstrict-inputs`, `--strict-whitelist FILE`.
pub fn init(args: &[String]) {
    let allow = args.iter().any(|a| a == "--allow-nonstrict-inputs");
    let wl = args.iter().position(|a| a == "--strict-whitelist").and_then(|i| args.get(i + 1)).cloned();
    let _ = GATE.set(Gate::new(allow, wl));
}

/// The process's gate (None in library and test code that did not install one: no deny then).
pub fn gate() -> Option<&'static Gate> {
    GATE.get()
}

/// Tests: installs a gate (once per process; false if one was installed already).
pub fn set_for_test(g: Gate) -> bool {
    GATE.set(g).is_ok()
}

/// The whitelist note for `.meta` files: "<sha256> <path>" of the whitelist that admitted inputs, if one did.
pub fn whitelist_note() -> Option<String> {
    gate().and_then(Gate::used_note)
}

/// What the gate decided about one input.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Admit {
    /// the assumption bits the input brings into the table (`Table::note_loaded_mode`): never `LATTICE_KEYS`, the
    /// key family of the run that wrote it (rule K makes a keyed input's family the run's own)
    pub bits: u16,
    /// an untagged input the whitelist established as strict
    pub whitelisted: bool,
    /// an input loaded only because of `--allow-nonstrict-inputs`
    pub allowed: bool,
    /// the whitelist could not be read (the input was admitted by `--allow-nonstrict-inputs`)
    pub wl_error: bool,
}

/// Whether the process's gate denies (it is installed and the run has no infinite-board option) and an input
/// of tag `tag` would be hashed: callers that read the file anyway hash it on that pass.
pub fn needs_hash(tag: Option<u16>) -> bool {
    tag.is_none() && gate().is_some() && run_mode() & ASSUMED == 0
}

/// The taint an input brings without the gate (a hints-only load): its assumption bits (not its key family), or
/// `UNTAGGED_INPUT`.
pub fn taint_of(tag: Option<u16>) -> Admit {
    Admit { bits: tag.map_or(UNTAGGED_INPUT, |t| t & ASSUMED & !LATTICE_KEYS), ..Admit::default() }
}

/// The gate's decision on one input: `what` names it in messages ("proofs file", "tree file"); `keyed`: it holds
/// table keys (rule K applies); `tag`: its tag (None: untagged); `sha`: its SHA-256 (asked only for an untagged
/// input under a denying gate, at most once). `run`: the run's mode (`run_mode()`). Messages start with a verb (the
/// caller puts the path first). See the module comment for the rules.
pub fn check_input(g: Option<&Gate>, run: u16, what: &str, keyed: bool, tag: Option<u16>, sha: &mut dyn FnMut() -> std::io::Result<[u8; 32]>) -> Result<Admit, String> {
    let strict = g.is_some() && run & ASSUMED == 0;
    let allow = g.is_some_and(|g| g.allow);
    let fam = |k: bool| if k { "lattice-canonical" } else { "board-canonical" };
    match tag {
        Some(t) => {
            if keyed && (t & LATTICE_KEYS != 0) != (run & LATTICE_KEYS != 0) {
                return Err(format!(
                    "holds {} table keys and this run uses {} ones (--lattice-sym without --lattice-merge-only makes them lattice-canonical): its records would name other positions. Not loaded",
                    fam(t & LATTICE_KEYS != 0),
                    fam(run & LATTICE_KEYS != 0)
                ));
            }
            // the assumptions it rests on; its key family is not one (`LATTICE` marks the lattice assumption)
            let bits = t & ASSUMED & !LATTICE_KEYS;
            if bits == 0 || !strict {
                return Ok(Admit { bits, ..Admit::default() });
            }
            if allow {
                return Ok(Admit { bits, allowed: true, ..Admit::default() });
            }
            let taints = UNTAGGED_INPUT | ADHOC_WHITELIST;
            if bits & !taints == 0 {
                Err(format!(
                    "is a {what} made from untagged inputs that the reviewed strict whitelist did not establish ({}: its run loaded them with --allow-nonstrict-inputs or through an ad hoc --strict-whitelist): a run without infinite-board options does not load it. Not loaded: whitelist those inputs once their runs are confirmed to have used no infinite-board option and make it again, or add --allow-nonstrict-inputs (this run's files are then tagged non-strict)",
                    names(bits)
                ))
            } else {
                Err(format!(
                    "is a {what} made under infinite-board assumptions ({}){}: a run without infinite-board options does not load it, so exploration results cannot pass as real-board proofs. Not loaded: run with the options it was made with, or add --allow-nonstrict-inputs to load it anyway (this run's files are then tagged non-strict)",
                    names(bits & !taints).replace(',', ", "),
                    if bits & taints != 0 { format!(" and from inputs no reviewed whitelist established ({})", names(bits & taints)) } else { String::new() }
                ))
            }
        }
        None => {
            if !strict {
                return Ok(Admit { bits: UNTAGGED_INPUT, ..Admit::default() });
            }
            let g = g.expect("strict implies a gate");
            let h = sha().map_err(|e| format!("is an untagged {what} and could not be hashed for the strict whitelist ({e}): not loaded"))?;
            match g.whitelist() {
                Ok(w) if w.contains(&h) => {
                    g.used.store(true, Relaxed);
                    Ok(Admit { bits: if w.adhoc { ADHOC_WHITELIST } else { 0 }, whitelisted: true, ..Admit::default() })
                }
                Ok(_) if allow => Ok(Admit { bits: UNTAGGED_INPUT, allowed: true, ..Admit::default() }),
                Ok(w) => Err(format!(
                    "is an untagged {what} (written before mode tags, or by an older build such as fast8), and its SHA-256 {} is not on the strict whitelist {}: a run without infinite-board options does not load it, since it may hold exploration proofs (--near, --lattice-sym, --box). Not loaded: add the hash to the whitelist once the run that made it (and every file that run loaded) is confirmed to have used no infinite-board option (`pente proofs-mode FILE` checks), or add --allow-nonstrict-inputs (this run's files are then tagged non-strict)",
                    crate::sha256::hex(&h),
                    w.path
                )),
                Err(_) if allow => Ok(Admit { bits: UNTAGGED_INPUT, allowed: true, wl_error: true, ..Admit::default() }),
                Err(e) => Err(format!("is an untagged {what}, and the strict whitelist could not be read ({e}): not loaded (give --strict-whitelist FILE, or add --allow-nonstrict-inputs)")),
            }
        }
    }
}

/// An input's mode and the gate's decision, for logs: "mode strict", "untagged, strict by the whitelist ...",
/// "untagged (mode unknown)", with the `--allow-nonstrict-inputs` and whitelist-error notes.
pub fn admit_text(tag: Option<u16>, a: &Admit) -> String {
    let wl = || gate().and_then(|g| g.whitelist().as_ref().ok());
    let mut s = match tag {
        Some(t) if t != 0 => format!("mode {}", mode_text(Some(t))),
        _ if a.whitelisted => match wl() {
            Some(w) => format!(
                "untagged, strict by the whitelist {} (sha256 {}){}",
                w.path,
                crate::sha256::hex(&w.sha),
                if w.adhoc { ", an ad hoc list: this run's files are tagged adhoc-whitelist" } else { "" }
            ),
            None => "untagged, strict by the whitelist".to_string(),
        },
        _ => "untagged (mode unknown)".to_string(),
    };
    if a.allowed {
        s += " (admitted by --allow-nonstrict-inputs: this run's files are tagged non-strict)";
    }
    if a.wl_error {
        if let Some(Err(e)) = gate().map(|g| g.whitelist()) {
            s += &format!("; the strict whitelist could not be read: {e}");
        }
    }
    s
}

// ---------------------------------------------------------------------------------------------------------------
// Checkers refuse infinite-board options.

/// Every option `ib::IbOpts::from_args` reads (tests/hygiene_tags.rs checks the list against ib.rs's source).
pub const IB_FLAGS: [&str; 15] = [
    "--near",
    "--near-quiet",
    "--near-last",
    "--near-seed",
    "--near-seed-full",
    "--near-p1",
    "--lattice-sym",
    "--lattice-merge-only",
    "--lattice-census",
    "--lattice-plies",
    "--lattice-rep-centre",
    "--box",
    "--box-p2",
    "--keep-counters",
    "--ib-profile",
];
/// the ones that take a value
const IB_VALUED: [&str; 5] = ["--near", "--near-last", "--near-p1", "--lattice-plies", "--box"];

/// Err (the options found) when `args` hold an infinite-board option: a command whose job is to confirm proofs
/// (verify, the unfolding, a certify) calls this first. Exact token match.
pub fn refuse_ib_flags(args: &[String]) -> Result<(), String> {
    let mut found = Vec::new();
    for (i, a) in args.iter().enumerate() {
        if IB_FLAGS.contains(&a.as_str()) {
            match args.get(i + 1).filter(|_| IB_VALUED.contains(&a.as_str())) {
                Some(v) => found.push(format!("{a} {v}")),
                None => found.push(a.clone()),
            }
        }
    }
    if found.is_empty() {
        return Ok(());
    }
    Err(format!(
        "does not take infinite-board options ({}): the checker reads them process-wide (ib::get), so it would check under the same assumptions. Remove them: a tree grown under them is checked on the real board without them.",
        found.join(", ")
    ))
}

// ---------------------------------------------------------------------------------------------------------------
// Duplicate flags.

/// One warning per flag given more than once in `args` (from `args[2]`, after the command), in order of first
/// appearance: every option reads its first occurrence (`main.rs` `arg`), so the later ones are ignored. A flag is
/// a token starting with "--" (longer than 2); its value is the next token, unless that starts with "--".
/// (Every farm row gives `--tt-gb` twice on purpose, first one wins: it gets this warning.)
pub fn duplicate_flag_warnings(args: &[String]) -> Vec<String> {
    let rest = args.get(2..).unwrap_or(&[]);
    let mut order: Vec<&str> = Vec::new();
    let mut seen: std::collections::HashMap<&str, Vec<Option<&str>>> = std::collections::HashMap::new();
    for (i, a) in rest.iter().enumerate() {
        if a.len() > 2 && a.starts_with("--") {
            let v = rest.get(i + 1).filter(|v| !v.starts_with("--")).map(String::as_str);
            let e = seen.entry(a.as_str()).or_default();
            if e.is_empty() {
                order.push(a.as_str());
            }
            e.push(v);
        }
    }
    let mut out = Vec::new();
    for f in order {
        let vs = &seen[f];
        if vs.len() < 2 {
            continue;
        }
        if vs.iter().all(Option::is_none) {
            out.push(format!("warning: {f} is given {} times (a switch: the repeats change nothing)", vs.len()));
        } else {
            let q: Vec<String> = vs.iter().map(|v| format!("\"{}\"", v.unwrap_or(""))).collect();
            out.push(format!(
                "warning: {f} is given {} times ({}): every option reads its first occurrence, so {} is used and the later ones are ignored",
                vs.len(),
                q.join(", "),
                q[0]
            ));
        }
    }
    out
}

// ---------------------------------------------------------------------------------------------------------------
// Provenance of a legacy file (`pente proofs-mode`).

/// Options of the exploration mode that lived only in the uncommitted fx-explore worktree (30 Nov - 1 Dec 2026:
/// `--explore-near D`, `--explore-window W`, `--explore-sym [0|1]`; A1, A2, A3). No build of master parses them and
/// no surviving binary holds that code's messages, but a legacy command line naming one is not taken as strict
/// (`scan_provenance`).
pub const EXPLORE_FLAGS: [&str; 3] = ["--explore-near", "--explore-window", "--explore-sym"];
/// Options of uncertified modes (A6: Gomoku mode, VCT zones, proof transfer). A legacy tree does not record them
/// (trees record them only since mode tags, an `uncertified` line), so a file whose runs named one is not taken as
/// established by the provenance scan (`proofs-mode` prints no whitelist line).
pub const UNCERTIFIED_FLAGS: [&str; 3] = ["--gomoku", "--threat", "--zone-transfer"];

/// What the run files next to a proofs or tree file say about the runs that made it (`scan_provenance`).
#[derive(Clone, Debug, Default)]
pub struct Provenance {
    /// files that held command lines or flags
    pub sources: Vec<String>,
    /// command lines (or flag files) read
    pub commands: usize,
    /// infinite-board options found, `EXPLORE_FLAGS` included ("--near 2 in t.log"), in any of them
    pub ib: Vec<String>,
    /// uncertified-mode options found (`UNCERTIFIED_FLAGS`), in any of them
    pub uncertified: Vec<String>,
    /// `--seed-proofs` files named, by any of them
    pub seeds: Vec<String>,
    /// logs' `command:` lines that wrote the file checked (it is their `--tree`, their `--proofs`, or their tree's
    /// proofs file)
    pub own: usize,
    /// of those, fresh starts (no `--resume`, no `--load-proofs`)
    pub own_fresh: usize,
    /// *.log files whose first command line that wrote the file resumed or reloaded it: the start it continued is
    /// not in that log (dfpn-tree appends every start of a tree to its log)
    pub resumed_first: Vec<String>,
}

/// Splits a command line into tokens: double quotes group (a log's `command:` line has none, so a value with
/// spaces comes back in pieces; `seed_values` and `opt_value` join them).
fn tokens(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let (mut cur, mut quoted, mut any) = (String::new(), false, false);
    for c in s.chars() {
        if c == '"' {
            quoted = !quoted;
            any = true;
        } else if c.is_whitespace() && !quoted {
            if any || !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
            any = false;
        } else {
            cur.push(c);
        }
    }
    if any || !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// The `--seed-proofs` files of a token list: the tokens up to the next option (pieces of an unquoted path with
/// spaces joined), split at commas.
fn seed_values(t: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, a) in t.iter().enumerate() {
        if a == "--seed-proofs" {
            let v: Vec<&str> = t[i + 1..].iter().take_while(|x| !x.starts_with("--")).map(String::as_str).collect();
            out.extend(v.join(" ").split(',').map(str::trim).filter(|x| !x.is_empty()).map(String::from));
        }
    }
    out
}

/// The value of option `name` in a token list, at its first occurrence (as `arg` reads it): the tokens after it up
/// to the next option, joined with spaces (a log's unquoted command line splits a path with spaces).
fn opt_value(t: &[String], name: &str) -> Option<String> {
    let i = t.iter().position(|a| a == name)?;
    let v: Vec<&str> = t[i + 1..].iter().take_while(|x| !x.starts_with("--")).map(String::as_str).collect();
    (!v.is_empty()).then(|| v.join(" "))
}

/// The proofs and tree files a command line writes: dfpn-tree's `--tree` and its proofs file (`--proofs`, or the
/// tree's `{stem}-proofs.bin`), another command's `--proofs` (dfpn-opening's default included). None for the
/// read-only tree commands (`--verify`, `--box-check`, `--dups`, `--show`).
fn outputs(t: &[String]) -> Vec<String> {
    let has = |f: &str| t.iter().any(|a| a == f);
    let label = if has("--free") { "free" } else { "tournament" };
    let mut out = Vec::new();
    if has("dfpn-tree") {
        if ["--verify", "--box-check", "--dups", "--show"].into_iter().any(has) {
            return out;
        }
        let tree = opt_value(t, "--tree").unwrap_or_else(|| format!("../data/trees/ptree-{label}.txt"));
        let stem = tree.strip_suffix(".txt").unwrap_or(&tree).to_string();
        out.push(opt_value(t, "--proofs").unwrap_or_else(|| format!("{stem}-proofs.bin")));
        out.push(tree);
    } else if let Some(p) = opt_value(t, "--proofs") {
        out.push(p);
    } else if has("dfpn-opening") {
        out.push(format!("../data/trees/proofs-{label}.bin"));
    }
    out
}

/// Whether the command-line path `v` names the file whose canonical path is `file`: `v` as given when absolute,
/// else under the repo root's native/ (the runs' usual working directory), the repo root, `dir`, and the current
/// directory. Only the very file matches (canonical paths), never another one of the same name.
fn names_file(v: &str, file: &std::path::Path, dir: &std::path::Path, root: Option<&std::path::Path>) -> bool {
    let v = std::path::Path::new(v.trim_matches('"'));
    let mut cands = Vec::new();
    if v.is_absolute() {
        cands.push(v.to_path_buf());
    } else {
        if let Some(r) = root {
            cands.push(r.join("native").join(v));
            cands.push(r.join(v));
        }
        cands.push(dir.join(v));
        cands.push(v.to_path_buf());
    }
    cands.iter().any(|c| std::fs::canonicalize(c).is_ok_and(|c| c == file))
}

/// Scans the directory of `file` (a proofs or tree file) for the runs that made it: args.txt, flags.txt and
/// config.txt (whole), and the `command:` lines of *.log and *.err files (dfpn-tree logs its command line at every
/// start, to its log and stderr; dfpn and dfpn-opening to stderr). Infinite-board and uncertified options and seeds
/// are collected from all of them (conservative: any run there); the command lines that wrote `file` (`own`,
/// `own_fresh`, `resumed_first`) are matched by path, from logs only (a flag file records no start). `root`: the
/// repo root, for relative paths.
pub fn scan_provenance(file: &std::path::Path, root: Option<&std::path::Path>) -> Provenance {
    use std::io::BufRead;
    let mut p = Provenance::default();
    let dir = file.parent().filter(|d| !d.as_os_str().is_empty()).unwrap_or(std::path::Path::new("."));
    let canon = std::fs::canonicalize(file).ok();
    let Ok(rd) = std::fs::read_dir(dir) else {
        return p;
    };
    let mut files: Vec<std::path::PathBuf> = rd.filter_map(|e| e.ok().map(|e| e.path())).filter(|f| f.is_file()).collect();
    files.sort();
    for f in files {
        let name = f.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        // (lines, Some(is a *.log) for a log's command lines, None for a flag file)
        let (lines, log): (Vec<String>, Option<bool>) = if ["args.txt", "flags.txt", "config.txt"].contains(&name.as_str()) {
            match std::fs::read_to_string(&f) {
                Ok(s) => (vec![s.replace(['\r', '\n'], " ")], None),
                Err(_) => continue,
            }
        } else if name.ends_with(".log") || name.ends_with(".err") {
            let Ok(h) = std::fs::File::open(&f) else {
                continue;
            };
            let l = std::io::BufReader::new(h).lines().map_while(Result::ok).filter_map(|l| l.split_once("command:").map(|(_, c)| c.to_string())).collect();
            (l, Some(name.ends_with(".log")))
        } else {
            continue;
        };
        if lines.is_empty() {
            continue;
        }
        p.sources.push(name.clone());
        let mut own_seen = false;
        for l in lines {
            p.commands += 1;
            let t = tokens(&l);
            for (i, a) in t.iter().enumerate() {
                let a = a.as_str();
                let next = t.get(i + 1).filter(|v| !v.starts_with("--"));
                if IB_FLAGS.contains(&a) || EXPLORE_FLAGS.contains(&a) {
                    let v = next.filter(|_| IB_VALUED.contains(&a) || EXPLORE_FLAGS.contains(&a)).map(|v| format!(" {v}")).unwrap_or_default();
                    p.ib.push(format!("{a}{v} in {name}"));
                }
                if UNCERTIFIED_FLAGS.contains(&a) {
                    let v = next.filter(|_| a != "--threat").map(|v| format!(" {v}")).unwrap_or_default();
                    p.uncertified.push(format!("{a}{v} in {name}"));
                }
            }
            for s in seed_values(&t) {
                if !p.seeds.contains(&s) {
                    p.seeds.push(s);
                }
            }
            if let (Some(is_log), Some(c)) = (log, canon.as_deref()) {
                if outputs(&t).iter().any(|o| names_file(o, c, dir, root)) {
                    let fresh = !t.iter().any(|a| a == "--resume" || a == "--load-proofs");
                    p.own += 1;
                    p.own_fresh += fresh as usize;
                    if is_log && !own_seen && !fresh {
                        p.resumed_first.push(name.clone());
                    }
                    own_seen = true;
                }
            }
        }
    }
    p
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wl(text: &str) -> Result<Whitelist, String> {
        Whitelist::parse(text, "test-wl.txt", false)
    }

    #[test]
    fn tags_and_texts() {
        assert!(tag_known(0) && tag_known(1) && tag_known(0x0013) && tag_known(KNOWN));
        assert!(!tag_known(0x0002), "no TAGGED bit");
        assert!(!tag_known(0x0401) && !tag_known(0x8001), "reserved bits");
        assert!(!tag_known(0x0021) && tag_known(0x0031), "a key family without the lattice assumption");
        assert_eq!(mode_line(0x0013), "0x0013 near,lattice");
        assert_eq!(mode_line(1), "0x0001 strict");
        assert_eq!(mode_line(0), "0x0000 untagged");
        assert_eq!(mode_text(Some(0x0013)), "non-strict (near, lattice)");
        assert_eq!(mode_text(Some(1)), "strict");
        assert_eq!(mode_text(None), "untagged (mode unknown)");
        for t in [1u16, 0x0013, 0x0101, 0x0353, KNOWN] {
            assert_eq!(parse_mode_line(&mode_line(t)), Some(t));
        }
        for bad in ["0x0000 untagged", "0x0002", "0x0401", "13", "0xzz", ""] {
            assert_eq!(parse_mode_line(bad), None, "{bad}");
        }
    }

    #[test]
    fn whitelist_parse() {
        let a = "a".repeat(64);
        let b = "B".repeat(64);
        let text = format!("\u{feff}# comment\r\n\r\n{a}  *data/x.bin  a note\r\n\\{b} data/y.txt\n  {a}  data/z.bin  duplicate digest\n");
        let w = wl(&text).unwrap();
        assert_eq!((w.len(), w.lines), (2, 3));
        assert!(w.contains(&crate::sha256::parse_hex(&a).unwrap()));
        assert!(w.contains(&crate::sha256::parse_hex(&"b".repeat(64)).unwrap()));
        assert!(!w.contains(&[0u8; 32]));
        let e = wl(&format!("# x\n{}  p  n\n", "a".repeat(63))).unwrap_err();
        assert!(e.contains("line 2"), "{e}");
        let e = wl(&format!("{a}\n")).unwrap_err();
        assert!(e.contains("no path"), "{e}");
    }

    #[test]
    fn check_input_matrix() {
        let h_wl = [7u8; 32];
        let h_no = [9u8; 32];
        let text = format!("{}  data/ok.bin  test\n", crate::sha256::hex(&h_wl));
        let strict = Gate::with_whitelist(false, wl(&text));
        let allow = Gate::with_whitelist(true, wl(&text));
        let broken = Gate::with_whitelist(false, Err("cannot read".into()));
        let broken_allow = Gate::with_whitelist(true, Err("cannot read".into()));
        let mut calls = 0;
        let run = |g: Option<&Gate>, run: u16, tag: Option<u16>, h: [u8; 32], calls: &mut i32| {
            check_input(g, run, "proofs file", true, tag, &mut || {
                *calls += 1;
                Ok(h)
            })
        };
        // no gate: no deny, taint only, never hashed
        assert_eq!(run(None, 0, Some(1), h_no, &mut calls).unwrap().bits, 0);
        assert_eq!(run(None, 0, Some(0x0013), h_no, &mut calls).unwrap().bits, 0x0012);
        assert_eq!(run(None, 0, None, h_no, &mut calls).unwrap().bits, UNTAGGED_INPUT);
        assert_eq!(calls, 0);
        // strict gate
        assert_eq!(run(Some(&strict), 0, Some(1), h_no, &mut calls).unwrap(), Admit::default());
        let e = run(Some(&strict), 0, Some(0x0013), h_no, &mut calls).unwrap_err();
        assert!(e.contains("infinite-board assumptions (near, lattice)"), "{e}");
        let e = run(Some(&strict), 0, Some(0x0101), h_no, &mut calls).unwrap_err();
        assert!(e.contains("untagged inputs"), "{e}");
        assert_eq!(calls, 0);
        let a = run(Some(&strict), 0, None, h_wl, &mut calls).unwrap();
        assert_eq!(a, Admit { bits: 0, whitelisted: true, ..Admit::default() });
        assert_eq!(calls, 1);
        let e = run(Some(&strict), 0, None, h_no, &mut calls).unwrap_err();
        assert!(e.contains(&crate::sha256::hex(&h_no)) && e.contains("test-wl.txt"), "{e}");
        assert_eq!(calls, 2);
        assert!(strict.used.load(Relaxed));
        let e = run(Some(&broken), 0, None, h_wl, &mut calls).unwrap_err();
        assert!(e.contains("could not be read"), "{e}");
        assert_eq!(calls, 3);
        // allow gate
        assert_eq!(run(Some(&allow), 0, Some(0x0013), h_no, &mut calls).unwrap(), Admit { bits: 0x0012, allowed: true, ..Admit::default() });
        assert_eq!(run(Some(&allow), 0, None, h_no, &mut calls).unwrap(), Admit { bits: UNTAGGED_INPUT, allowed: true, ..Admit::default() });
        assert_eq!(run(Some(&allow), 0, None, h_wl, &mut calls).unwrap(), Admit { bits: 0, whitelisted: true, ..Admit::default() });
        assert_eq!(run(Some(&broken_allow), 0, None, h_wl, &mut calls).unwrap(), Admit { bits: UNTAGGED_INPUT, allowed: true, wl_error: true, ..Admit::default() });
        assert_eq!(calls, 6);
        // an infinite-board run (near, lattice merge-only) with a gate: loads anything, never hashes
        assert_eq!(run(Some(&strict), 0x12, Some(0x0013), h_no, &mut calls).unwrap().bits, 0x0012);
        assert_eq!(run(Some(&strict), 0x12, None, h_no, &mut calls).unwrap().bits, UNTAGGED_INPUT);
        assert_eq!(calls, 6);
        // rule K: key families must agree, whatever the gate
        for g in [None, Some(&strict), Some(&allow)] {
            let e = run(g, 0x12, Some(0x0031), h_no, &mut calls).unwrap_err();
            assert!(e.contains("lattice-canonical table keys"), "{e}");
            let e = run(g, 0x32, Some(0x0013), h_no, &mut calls).unwrap_err();
            assert!(e.contains("board-canonical table keys"), "{e}");
        }
        // the key family is no taint: a same-family file brings its assumptions only
        assert_eq!(run(Some(&strict), 0x32, Some(0x0033), h_no, &mut calls).unwrap().bits, 0x0012);
        // a tree file holds no keys: no rule K, and its key family (another than the run's here) is no taint
        assert_eq!(check_input(None, 0x12, "tree file", false, Some(0x0031), &mut || Ok(h_no)).unwrap().bits, 0x0010);
        assert_eq!(check_input(Some(&strict), 0x12, "tree file", false, Some(0x0033), &mut || Ok(h_no)).unwrap().bits, 0x0012);
        assert_eq!(taint_of(Some(0x0033)).bits, 0x0012);
        assert_eq!(taint_of(None).bits, UNTAGGED_INPUT);
        // a strict run refuses a lattice tree (its assumption, not its key family, named)
        let e = check_input(Some(&strict), 0, "tree file", false, Some(0x0031), &mut || Ok(h_no)).unwrap_err();
        assert!(e.contains("assumptions (lattice)"), "{e}");
        // an ad hoc whitelist taints
        let adhoc = Gate::with_whitelist(false, Whitelist::parse(&text, "x-wl.txt", true));
        assert_eq!(check_input(Some(&adhoc), 0, "tree file", false, None, &mut || Ok(h_wl)).unwrap(), Admit { bits: ADHOC_WHITELIST, whitelisted: true, ..Admit::default() });
    }

    #[test]
    fn duplicate_flags() {
        let a = |s: &[&str]| -> Vec<String> { ["pente", "cmd"].iter().chain(s).map(|x| x.to_string()).collect() };
        let w = duplicate_flag_warnings(&a(&["--tt-gb", "3", "--threads", "1", "--tt-gb", "1.5"]));
        assert_eq!(w.len(), 1);
        assert!(w[0].contains("--tt-gb is given 2 times (\"3\", \"1.5\")") && w[0].contains("\"3\" is used"), "{}", w[0]);
        let w = duplicate_flag_warnings(&a(&["--free", "--free"]));
        assert_eq!(w, vec!["warning: --free is given 2 times (a switch: the repeats change nothing)".to_string()]);
        let w = duplicate_flag_warnings(&a(&["--lattice-plies", "-1", "--lattice-plies", "2"]));
        assert!(w[0].contains("(\"-1\", \"2\")"), "{}", w[0]);
        assert!(duplicate_flag_warnings(&a(&["--tt-gb", "3", "--free", "--threads", "2"])).is_empty());
        // the command itself is not scanned
        assert!(duplicate_flag_warnings(&["pente".into(), "--x".into(), "--x".into()]).is_empty());
    }

    #[test]
    fn refusing_ib_flags() {
        let a = |s: &[&str]| -> Vec<String> { ["pente", "dfpn-tree"].iter().chain(s).map(|x| x.to_string()).collect() };
        assert!(refuse_ib_flags(&a(&["--verify", "--tree", "t.txt"])).is_ok());
        let e = refuse_ib_flags(&a(&["--verify", "--near", "2", "--near-quiet"])).unwrap_err();
        assert!(e.contains("--near 2, --near-quiet"), "{e}");
        assert!(refuse_ib_flags(&a(&["--box-p2"])).is_err());
        assert!(refuse_ib_flags(&a(&["--box-check", "7"])).is_ok());
    }

    #[test]
    fn provenance_scan() {
        let base = std::env::temp_dir().join(format!("pente-hyg-prov-{}", std::process::id()));
        let a = base.join("a b");
        let b = base.join("b");
        std::fs::create_dir_all(&a).unwrap();
        std::fs::create_dir_all(&b).unwrap();
        for f in ["t.txt", "t-proofs.bin", "u.txt"] {
            std::fs::write(a.join(f), b"x").unwrap();
        }
        std::fs::write(b.join("t.txt"), b"x").unwrap();
        let ad = a.to_string_lossy().into_owned();
        // a's tree was resumed from a copy: its log starts with the resume (an unquoted path with a space)
        std::fs::write(
            a.join("t.log"),
            format!("[     0.0 s] command: X:\\fast8.exe dfpn-tree --root K10 J11 --tree {ad}/t.txt --resume --seed-proofs {ad}/s.bin\n[     1.0 s] other\n"),
        )
        .unwrap();
        // another tree's fresh start in the same directory, and flags with an exploration and a Gomoku option
        std::fs::write(a.join("u.log"), format!("[     0.0 s] command: X:\\fast8.exe dfpn-tree --tree {ad}/u.txt --near 2\n")).unwrap();
        std::fs::write(a.join("args.txt"), "dfpn-tree --explore-near 3 --gomoku 1 --threat\r\n").unwrap();
        let p = scan_provenance(&a.join("t.txt"), None);
        assert_eq!((p.commands, p.own, p.own_fresh), (3, 1, 0), "{p:?}");
        assert_eq!(p.resumed_first, vec!["t.log".to_string()]);
        assert_eq!(p.sources, vec!["args.txt", "t.log", "u.log"]);
        assert_eq!(p.seeds, vec![format!("{ad}/s.bin")]);
        assert_eq!(p.ib, vec!["--explore-near 3 in args.txt".to_string(), "--near 2 in u.log".to_string()]);
        assert_eq!(p.uncertified, vec!["--gomoku 1 in args.txt".to_string(), "--threat in args.txt".to_string()]);
        // the tree's proofs file is attributed by the default name; the other tree by its own command line
        assert_eq!(scan_provenance(&a.join("t-proofs.bin"), None).own, 1);
        let pu = scan_provenance(&a.join("u.txt"), None);
        assert_eq!((pu.own, pu.own_fresh, pu.resumed_first.len()), (1, 1, 0));
        // b: a fresh start (relative path, cwd b), then a resume; a stderr copy of a later segment starting with
        // the resume is no log (no first-line rule); a read-only verify names the tree but writes nothing
        std::fs::write(b.join("t.log"), "command: p.exe dfpn-tree --tree t.txt --free\ncommand: p.exe dfpn-tree --tree t.txt --free --resume\n").unwrap();
        std::fs::write(b.join("s2.err"), "command: p.exe dfpn-tree --tree t.txt --free --resume\ncommand: p.exe dfpn-tree --verify --tree t.txt\n").unwrap();
        let p = scan_provenance(&b.join("t.txt"), None);
        assert_eq!((p.commands, p.own, p.own_fresh), (4, 3, 1), "{p:?}");
        assert!(p.resumed_first.is_empty() && p.ib.is_empty() && p.uncertified.is_empty(), "{p:?}");
        // --load-proofs (dfpn, dfpn-opening reloading their own --proofs file) is no fresh start either
        std::fs::write(b.join("o.bin"), b"x").unwrap();
        std::fs::write(b.join("o.log"), "command: p.exe dfpn-opening --free --proofs o.bin --load-proofs\n").unwrap();
        let p = scan_provenance(&b.join("o.bin"), None);
        assert_eq!((p.own, p.own_fresh, p.resumed_first.clone()), (1, 0, vec!["o.log".to_string()]));
        let _ = std::fs::remove_dir_all(&base);
    }

    #[test]
    fn provenance_tokens() {
        let t = tokens("dfpn-tree --root \"K10 J11\" --seed-proofs \"C:/a b/x.bin,C:/c/y.bin\" --near 2");
        assert_eq!(t[2], "K10 J11");
        assert_eq!(seed_values(&t), vec!["C:/a b/x.bin".to_string(), "C:/c/y.bin".to_string()]);
        let t = tokens(" fast.exe dfpn-tree --seed-proofs C:\\Pente Solver\\x.bin --resume");
        assert_eq!(seed_values(&t), vec!["C:\\Pente Solver\\x.bin".to_string()]);
    }
}
