import Std.Tactic.BVDecide
/-! Sets of points as six 64-bit words, and what each operation means bit by bit. -/
namespace PenteCert

structure V where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
deriving DecidableEq, Inhabited

namespace V

def zero : V := ⟨0,0,0,0,0,0⟩
@[always_inline, inline] def and (x y : V) : V := ⟨x.a &&& y.a, x.b &&& y.b, x.c &&& y.c, x.d &&& y.d, x.e &&& y.e, x.f &&& y.f⟩
@[always_inline, inline] def or (x y : V) : V := ⟨x.a ||| y.a, x.b ||| y.b, x.c ||| y.c, x.d ||| y.d, x.e ||| y.e, x.f ||| y.f⟩
/-- x without y -/
@[always_inline, inline] def diff (x y : V) : V := ⟨x.a &&& ~~~y.a, x.b &&& ~~~y.b, x.c &&& ~~~y.c, x.d &&& ~~~y.d, x.e &&& ~~~y.e, x.f &&& ~~~y.f⟩
@[always_inline, inline] def isZero (x : V) : Bool := (x.a ||| x.b ||| x.c ||| x.d ||| x.e ||| x.f) == 0
/-- Down by 0 < k < 64. -/
@[always_inline, inline] def dn (x : V) (k : UInt64) : V :=
  let j := 64 - k
  ⟨(x.a >>> k) ||| (x.b <<< j), (x.b >>> k) ||| (x.c <<< j), (x.c >>> k) ||| (x.d <<< j), (x.d >>> k) ||| (x.e <<< j), (x.e >>> k) ||| (x.f <<< j), x.f >>> k⟩
/-- Up by 0 < k < 64. -/
@[always_inline, inline] def up (x : V) (k : UInt64) : V :=
  let j := 64 - k
  ⟨x.a <<< k, (x.b <<< k) ||| (x.a >>> j), (x.c <<< k) ||| (x.b >>> j), (x.d <<< k) ||| (x.c >>> j), (x.e <<< k) ||| (x.d >>> j), (x.f <<< k) ||| (x.e >>> j)⟩

@[inline] def word (x : V) (i : UInt64) : UInt64 :=
  if i == 0 then x.a else if i == 1 then x.b else if i == 2 then x.c else if i == 3 then x.d else if i == 4 then x.e else if i == 5 then x.f else 0
@[inline] def test (x : V) (i : UInt64) : Bool := ((x.word (i >>> 6)) >>> (i &&& 63)) &&& 1 == 1
@[inline] def one (i : UInt64) : V :=
  let w := (1 : UInt64) <<< (i &&& 63); let k := i >>> 6
  ⟨if k == 0 then w else 0, if k == 1 then w else 0, if k == 2 then w else 0, if k == 3 then w else 0, if k == 4 then w else 0, if k == 5 then w else 0⟩
@[inline] def lowWord (k w n : UInt64) : UInt64 := if n < k then 0xFFFFFFFFFFFFFFFF else if n == k then w else 0
/-- Bits below i. -/
def below (i : UInt64) : V :=
  let k := i >>> 6
  let w := ((1 : UInt64) <<< (i &&& 63)) - 1
  ⟨lowWord k w 0, lowWord k w 1, lowWord k w 2, lowWord k w 3, lowWord k w 4, lowWord k w 5⟩

theorem test_and (x y : V) (i : UInt64) : (x.and y).test i = (x.test i && y.test i) := by
  simp only [test, and, word]; bv_decide
theorem test_or (x y : V) (i : UInt64) : (x.or y).test i = (x.test i || y.test i) := by
  simp only [test, or, word]; bv_decide
theorem test_diff (x y : V) (i : UInt64) (h : i < 384) : (x.diff y).test i = (x.test i && !y.test i) := by
  simp only [test, diff, word]; bv_decide
theorem test_zero (i : UInt64) : zero.test i = false := by simp only [test, zero, word]; bv_decide
theorem test_one (i j : UInt64) (h : i < 384) : (one i).test j = (i == j) := by
  simp only [test, one, word]; bv_decide
theorem test_below (i j : UInt64) (h : i < 385) (h' : j < 384) : (below i).test j = decide (j < i) := by
  simp only [test, below, word, lowWord]; bv_decide
theorem isZero_test (x : V) (h : x.isZero = true) (i : UInt64) : x.test i = false := by
  simp only [test, isZero, word] at *; bv_decide
theorem test_lt (x : V) (i : UInt64) (h : x.test i = true) : i < 384 := by
  simp only [test, word] at *; bv_decide

theorem test_dn1 (x : V) (i : UInt64) (h : i < 384) : (x.dn 1).test i = x.test (i + 1) := by simp only [test, dn, word]; bv_decide
theorem test_dn19 (x : V) (i : UInt64) (h : i < 384) : (x.dn 19).test i = x.test (i + 19) := by simp only [test, dn, word]; bv_decide
theorem test_dn20 (x : V) (i : UInt64) (h : i < 384) : (x.dn 20).test i = x.test (i + 20) := by simp only [test, dn, word]; bv_decide
theorem test_dn21 (x : V) (i : UInt64) (h : i < 384) : (x.dn 21).test i = x.test (i + 21) := by simp only [test, dn, word]; bv_decide
theorem test_up1 (x : V) (i : UInt64) (h : i < 384) : (x.up 1).test i = (decide (1 ≤ i) && x.test (i - 1)) := by simp only [test, up, word]; bv_decide
theorem test_up19 (x : V) (i : UInt64) (h : i < 384) : (x.up 19).test i = (decide (19 ≤ i) && x.test (i - 19)) := by simp only [test, up, word]; bv_decide
theorem test_up20 (x : V) (i : UInt64) (h : i < 384) : (x.up 20).test i = (decide (20 ≤ i) && x.test (i - 20)) := by simp only [test, up, word]; bv_decide
theorem test_up21 (x : V) (i : UInt64) (h : i < 384) : (x.up 21).test i = (decide (21 ≤ i) && x.test (i - 21)) := by simp only [test, up, word]; bv_decide

end V
end PenteCert
