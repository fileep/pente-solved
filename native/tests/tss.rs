//! Threat-space search (tss.rs): finds a win that needs threes (no fours on the board, so continuous fours find
//! nothing), and df-pn with the pre-check on (`ProveOpts::tss`) proves it.
use pente_core::board::*;
use pente_core::dfpn::*;
use pente_core::prove::*;
use pente_core::threat::*;
use pente_core::tss::Tss;

/// Player 1 to move with a horizontal pair (I10 J10) and a vertical pair (L11 L12) whose shared extension L10 makes
/// two open threes; Player 2's stones are in the corners.
fn double_three() -> Position {
    let mv = [idx(9, 9), idx(0, 0), idx(8, 9), idx(18, 0), idx(10, 10), idx(0, 18), idx(10, 11), idx(18, 18)];
    Position::from_moves(&mv, false).unwrap()
}

#[test]
fn tss_finds_a_double_three() {
    let mut p = double_three();
    assert_eq!(p.to_move, 1);
    assert!(Vcf::new(20_000).solve(&mut p, 10).is_none(), "no fours: continuous fours cannot win");
    let mut t = Tss::new(16);
    let w = t.solve(&mut p, 4);
    assert!(w.contains(&(idx(10, 9) as u16)), "found {:?}", w.iter().map(|&c| cell_name(c as usize)).collect::<Vec<_>>());
}

#[test]
fn dfpn_with_precheck_proves_it() {
    for bits in [1u8, 5, 13] {
        let tt = Table::with_bytes(16 << 20);
        let mut p = double_three();
        let o = ProveOpts { tss: bits, tss_nodes: 300, max_depth: 40, ..Default::default() };
        let mut d = Dfpn::new(&tt, 1, o);
        d.limit = 50_000;
        assert_eq!(d.solve(&mut p), Some(true), "tss bits {bits}");
        assert!(d.stats.tss_calls > 0, "tss bits {bits}: the pre-check ran");
    }
}
