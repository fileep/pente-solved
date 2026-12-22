//! The golden certificates: built here, compared byte for byte with tests/golden/**.pcrt (CERT_BLESS=1 rewrites
//! them and golden.txt), and checked against their expected verdicts. The worked example of cert-format.md is
//! g01, byte for byte.
mod common;
use common::*;

#[test]
fn goldens_match_files_and_verdicts() {
    let dir = golden_dir();
    let bless = std::env::var("CERT_BLESS").is_ok_and(|v| v == "1");
    let mut lines = vec!["# golden certificates and the verdict the real checker gives (tests/golden.rs; CERT_BLESS=1 rewrites)".to_string()];
    let all: Vec<(bool, Golden)> = true_goldens().into_iter().map(|g| (true, g)).chain(false_goldens().into_iter().map(|g| (false, g))).collect();
    for (is_true, g) in &all {
        let file = if *is_true { format!("{}.pcrt", g.name) } else { format!("false/{}.pcrt", g.name) };
        let path = dir.join(&file);
        let v = verdict(&g.bytes);
        assert_eq!(v, g.expect, "{}: {} (got {v})", g.name, g.what);
        if bless {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, &g.bytes).unwrap();
        } else {
            let on_disk = std::fs::read(&path).unwrap_or_else(|e| panic!("{file}: {e} (run with CERT_BLESS=1 once)"));
            assert_eq!(on_disk, g.bytes, "{file} differs from its builder (CERT_BLESS=1 rewrites)");
        }
        lines.push(format!("{file} {} # {}", g.expect, g.what));
        println!("{file}: {} bytes, {v}", g.bytes.len());
    }
    let txt = lines.join("\n") + "\n";
    if bless {
        std::fs::write(dir.join("golden.txt"), &txt).unwrap();
    } else {
        assert_eq!(std::fs::read_to_string(dir.join("golden.txt")).unwrap().replace("\r\n", "\n"), txt, "golden.txt is stale");
    }
}

#[test]
fn worked_example_bytes() {
    // cert-format.md section 2: g01, 71 bytes
    let g = &true_goldens()[0];
    let hex: String = g.bytes.iter().map(|b| format!("{b:02X}")).collect();
    assert_eq!(
        hex,
        concat!(
            "50454E5443455254", "0100", "0100", "01", "00", "0800", "B400", "3901", "C700", "4200", "DA00", "3601", "A100", "3C01",
            "53", "01", "00", "00", "0400", "A100", "B400", "C700", "DA00", "0400", "4200", "3601", "3901", "3C01", "02000000", "828E",
            "45", "0100000000000000"
        )
    );
    assert_eq!(g.bytes.len(), 71);
}

#[test]
fn golden_files_read_back_with_their_verdicts() {
    for (file, b, expect) in read_goldens() {
        let v = verdict(&b);
        let short = v.split(':').next().unwrap();
        assert!(v == expect || (expect.starts_with("REJECTED") && short == "REJECTED" && expect == v), "{file}: expected {expect}, got {v}");
    }
}

#[test]
fn census_agrees_with_the_goldens() {
    for g in true_goldens() {
        let c = certcheck::census::census_file(&g.bytes[..]).unwrap();
        assert!(c.errors.is_empty(), "{}: {:?}", g.name, c.errors);
        assert_eq!(c.holes, if g.name == "g10-hole" { 1 } else { 0 }, "{}", g.name);
    }
    let g09 = true_goldens().into_iter().find(|g| g.name == "g09-ref-symmetry").unwrap();
    let c = certcheck::census::census_file(&g09.bytes[..]).unwrap();
    assert_eq!(c.items[5], 2);
    assert_eq!(c.refs_sym, 1);
    assert_eq!(c.refs_by_sym[4], 1);
    // g14: one REF under each of s = 1, 2, 3 (the quarter turns tell the REF direction apart)
    let g14 = true_goldens().into_iter().find(|g| g.name == "g14-ref-quarter-turns").unwrap();
    let c = certcheck::census::census_file(&g14.bytes[..]).unwrap();
    assert_eq!((c.refs_by_sym[0], c.refs_by_sym[1], c.refs_by_sym[2], c.refs_by_sym[3]), (1, 1, 1, 1), "g14 REFs by symmetry {:?}", c.refs_by_sym);
    let g11 = true_goldens().into_iter().find(|g| g.name == "g11-template").unwrap();
    let c = certcheck::census::census_file(&g11.bytes[..]).unwrap();
    assert!(c.template_instances > 300, "g11 template instances {}", c.template_instances);
    println!("{}", c.report("g11", None, &[10.0]));
}

#[test]
fn ast_round_trip() {
    for g in true_goldens().into_iter().chain(false_goldens()) {
        let c = certcheck::ast::parse(&g.bytes).unwrap_or_else(|e| panic!("{}: {e}", g.name));
        assert_eq!(certcheck::ast::encode(&c), g.bytes, "{}", g.name);
    }
}

#[test]
fn rejections_locate_their_item() {
    // `certcheck dump --at R:O`: every false golden's rejection (record, body offset) leads to a description, and
    // the item rejection reasons name the item kind the checker was at
    let mut n = 0;
    for g in false_goldens() {
        let Err(r) = check_bytes(&g.bytes) else { panic!("{} accepted", g.name) };
        let Some(rec) = r.record else { continue };
        let c = certcheck::ast::parse(&g.bytes).unwrap();
        let t = certcheck::ast::locate(&c, rec as usize, r.offset as usize).unwrap_or_else(|e| panic!("{}: {e}", g.name));
        println!("{} ({:?}):\n{t}", g.name, r.why);
        let line = t.lines().last().unwrap();
        use certcheck::check::Why;
        match r.why {
            Why::NotWon | Why::Illegal => assert!(line.contains("P1WIN") || line.contains("template"), "{}: {line}", g.name),
            Why::DefCaptures(_) | Why::DefOnDefault(_) | Why::P2Wins(_) => assert!(line.contains("P2") || line.contains("slot"), "{}: {line}", g.name),
            Why::RefTarget | Why::RefMismatch => assert!(line.contains("REF"), "{}: {line}", g.name),
            _ => {}
        }
        n += 1;
    }
    assert!(n >= 12, "{n} located");
}
