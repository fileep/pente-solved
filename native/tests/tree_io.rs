use pente_core::board::*;
use pente_core::tree::*;
#[test]
fn compact_roundtrip() {
    let mut t = Tree::new(&[CENTER], true, TreeOpts::default()).unwrap();
    for _ in 0..300 {
        t.grow();
    }
    let d = t.to_compact();
    let u = Tree::from_compact(&[CENTER], true, TreeOpts::default(), &d).unwrap();
    assert_eq!(t.nodes.len(), u.nodes.len());
    for (a, b) in t.nodes.iter().zip(&u.nodes) {
        assert_eq!((a.key, a.parent, a.first, a.nch, a.depth, a.mv, a.val), (b.key, b.parent, b.first, b.nch, b.depth, b.mv, b.val));
        assert_eq!(a.flags & F_LINK, b.flags & F_LINK);
    }
    let p = t.pruned(3);
    let v = Tree::from_compact(&[CENTER], true, TreeOpts::default(), &p).unwrap();
    assert!(v.nodes.len() <= t.nodes.len() && v.nodes.len() > 1);
    let mut u = u;
    for _ in 0..50 {
        assert!(u.grow());
    }
}
