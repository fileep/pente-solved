import PenteCert.Spec
import PenteCert.Check
/-! The word operations read lines of the board: neighbours, captures, fives. -/
namespace PenteCert
open Pente V

instance (p : Pt) : Decidable (OnBoard p) := by unfold OnBoard; infer_instance

/-- The bit of a point. -/
def idx (p : Pt) : UInt64 := (20 * p.2 + p.1).toNat.toUInt64

/-- p is on the board and in S. -/
def holds (S : V) (p : Pt) : Prop := OnBoard p ∧ S.test (idx p) = true
instance (S : V) (p : Pt) : Decidable (holds S p) := by unfold holds; infer_instance

/-- S has no bit outside the board. -/
def Sub (S : V) : Prop := ∀ i, S.test i = true → board.test i = true

theorem idx_toNat (p : Pt) (h : OnBoard p) : (idx p).toNat = (20 * p.2 + p.1).toNat := by
  unfold OnBoard at h; unfold idx
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt; omega

theorem idx_lt (p : Pt) (h : OnBoard p) : idx p < 384 := by
  rw [UInt64.lt_iff_toNat_lt, idx_toNat p h]
  unfold OnBoard at h
  have : (384 : UInt64).toNat = 384 := by decide
  omega

theorem idx_inj (p q : Pt) (hp : OnBoard p) (hq : OnBoard q) (h : idx p = idx q) : p = q := by
  have := congrArg UInt64.toNat h
  rw [idx_toNat p hp, idx_toNat q hq] at this
  unfold OnBoard at hp hq
  apply Prod.ext <;> omega

/-- Directions with the bit distance of one step. -/
def offs : List (Pt × UInt64) :=
  [((1,0),1), ((-1,0),-1), ((0,1),20), ((0,-1),-20), ((1,1),21), ((-1,-1),-21), ((-1,1),19), ((1,-1),-19)]

theorem geo_fin : ∀ x y : Fin 19, ∀ t ∈ offs,
    let p : Pt := ((x.val : Int), (y.val : Int))
    (OnBoard (step p t.1 1) → idx (step p t.1 1) = idx p + t.2) ∧
    (¬ OnBoard (step p t.1 1) → board.test (idx p + t.2) = false) := by decide +kernel

theorem geo_up : ∀ x y : Fin 19, ∀ t ∈ offs,
    let p : Pt := ((x.val : Int), (y.val : Int))
    0 - t.2 < 64 → OnBoard (step p t.1 1) → 0 - t.2 ≤ idx p := by decide +kernel

theorem fins (p : Pt) (h : OnBoard p) : ∃ x y : Fin 19, p = ((x.val : Int), (y.val : Int)) := by
  unfold OnBoard at h
  refine ⟨⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩, ?_⟩
  apply Prod.ext <;> simp <;> omega

/-- f S holds at p exactly when the neighbour of p in direction d is on the board and in S. -/
def Nb (f : V → V) (d : Pt) : Prop :=
  ∀ S, Sub S → ∀ p, OnBoard p → ((f S).test (idx p) = true ↔ holds S (step p d 1))

theorem nb_dn (k : UInt64) (d : Pt) (hm : (d, k) ∈ offs)
    (h : ∀ (x : V) (i : UInt64), i < 384 → (x.dn k).test i = x.test (i + k)) : Nb (·.dn k) d := by
  intro S hS p hp
  have hlt := idx_lt p hp
  obtain ⟨x, y, rfl⟩ := fins p hp
  have g := geo_fin x y _ hm
  simp only at g ⊢
  rw [h S _ hlt]
  unfold holds
  by_cases hb : OnBoard (step (↑↑x, ↑↑y) d 1)
  · rw [g.1 hb]; simp [hb]
  · simp only [hb, false_and, iff_false]
    intro hs; have := hS _ hs; rw [g.2 hb] at this; cases this

theorem nb_up (k : UInt64) (d : Pt) (hm : (d, -k) ∈ offs) (hk : k < 64)
    (h : ∀ (x : V) (i : UInt64), i < 384 → (x.up k).test i = (decide (k ≤ i) && x.test (i - k))) : Nb (·.up k) d := by
  intro S hS p hp
  have hlt := idx_lt p hp
  obtain ⟨x, y, rfl⟩ := fins p hp
  have g := geo_fin x y _ hm
  have u := geo_up x y _ hm
  have e : 0 - -k = k := by bv_decide
  simp only [e] at g u ⊢
  rw [h S _ hlt]
  have e2 : ∀ i : UInt64, i - k = i + -k := by intro i; bv_decide
  rw [e2]
  unfold holds
  by_cases hb : OnBoard (step (↑↑x, ↑↑y) d 1)
  · rw [g.1 hb]; simp [hb, u hk hb]
  · simp only [hb, false_and, iff_false, Bool.and_eq_true, not_and]
    intro _ hs; have := hS _ hs; rw [g.2 hb] at this; cases this

theorem nb_r : Nb (·.dn 1) (1,0) := nb_dn 1 _ (by decide) test_dn1
theorem nb_l : Nb (·.up 1) (-1,0) := nb_up 1 _ (by decide) (by decide) test_up1
theorem nb_d : Nb (·.dn 20) (0,1) := nb_dn 20 _ (by decide) test_dn20
theorem nb_u : Nb (·.up 20) (0,-1) := nb_up 20 _ (by decide) (by decide) test_up20
theorem nb_dr : Nb (·.dn 21) (1,1) := nb_dn 21 _ (by decide) test_dn21
theorem nb_ul : Nb (·.up 21) (-1,-1) := nb_up 21 _ (by decide) (by decide) test_up21
theorem nb_dl : Nb (·.dn 19) (-1,1) := nb_dn 19 _ (by decide) test_dn19
theorem nb_ur : Nb (·.up 19) (1,-1) := nb_up 19 _ (by decide) (by decide) test_up19

theorem sub_and (S T : V) (h : Sub S) : Sub (S.and T) := by
  intro i hi; rw [test_and] at hi; simp at hi; exact h i hi.1

theorem holds_and (S T : V) (p : Pt) : holds (S.and T) p ↔ holds S p ∧ T.test (idx p) = true := by
  unfold holds; rw [test_and]; simp [and_assoc]

theorem step_step (p d : Pt) (a b : Int) : step (step p d a) d b = step p d (a + b) := by
  unfold step; apply Prod.ext <;> simp [Int.add_mul] <;> omega

theorem step_neg (p d : Pt) (k : Int) : step p (-d.1, -d.2) k = step p d (-k) := by
  unfold step; simp [Int.neg_mul, Int.mul_neg]

theorem nb_and {f : V → V} {d : Pt} (hf : Nb f d) (S T : V) (hS : Sub S) (p : Pt) (hp : OnBoard p) :
    (f (S.and T)).test (idx p) = true ↔ holds S (step p d 1) ∧ T.test (idx (step p d 1)) = true := by
  rw [hf _ (sub_and S T hS) p hp, holds_and]

theorem tri_iff {f : V → V} {d : Pt} (hf : Nb f d) (own opp : V) (h1 : Sub own) (h2 : Sub opp) (p : Pt) (hp : OnBoard p) :
    (tri f own opp).test (idx p) = true ↔
      holds opp (step p d 1) ∧ holds opp (step p d 2) ∧ holds own (step p d 3) := by
  unfold tri
  rw [nb_and hf _ _ h2 p hp]
  constructor
  · rintro ⟨a, b⟩
    rw [nb_and hf _ _ h2 _ a.1] at b
    obtain ⟨b, c⟩ := b
    rw [hf _ h1 _ b.1] at c
    simp only [step_step] at b c
    exact ⟨a, b, c⟩
  · rintro ⟨a, b, c⟩
    refine ⟨a, ?_⟩
    rw [nb_and hf _ _ h2 _ a.1]
    simp only [step_step]
    refine ⟨b, ?_⟩
    have e := hf _ h1 _ b.1
    simp only [step_step] at e
    exact e.2 c

/-- The n-th `f`-mask of a run. -/
theorem run1 {f : V → V} {d : Pt} (hf : Nb f d) (s T : V) (h : Sub s) (P : Pt → Prop)
    (hT : ∀ p, OnBoard p → (T.test (idx p) = true ↔ P p)) (p : Pt) (hp : OnBoard p) :
    (f (s.and T)).test (idx p) = true ↔ holds s (step p d 1) ∧ P (step p d 1) := by
  rw [nb_and hf _ _ h p hp]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, (hT _ a.1).1 b⟩
  · rintro ⟨a, b⟩; exact ⟨a, (hT _ a.1).2 b⟩

theorem axis_iff {f g : V → V} {d : Pt} (hf : Nb f d) (hg : Nb g (-d.1, -d.2)) (s acc : V) (h : Sub s) (p : Pt)
    (hp : OnBoard p) :
    (fivesAxis f g s acc).test (idx p) = true ↔ acc.test (idx p) = true ∨
      ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → holds s (step p d (j - k)) := by
  have a1 := fun p hp => hf s h p hp
  have a2 := run1 hf s _ h _ a1
  have a3 := run1 hf s _ h _ a2
  have a4 := run1 hf s _ h _ a3
  have b1 := fun p hp => hg s h p hp
  have b2 := run1 hg s _ h _ b1
  have b3 := run1 hg s _ h _ b2
  have b4 := run1 hg s _ h _ b3
  simp only [step_step, step_neg, Int.reduceAdd, Int.reduceNeg] at a1 a2 a3 a4 b1 b2 b3 b4
  unfold fivesAxis
  simp only [test_or, test_and, Bool.or_eq_true, Bool.and_eq_true, a1 p hp, a2 p hp, a3 p hp, a4 p hp, b1 p hp, b2 p hp, b3 p hp, b4 p hp]
  refine or_congr Iff.rfl ?_
  have key : ∀ P : Int → Prop,
      ((P 1 ∧ P 2 ∧ P 3 ∧ P 4) ∨ ((P 1 ∧ P 2 ∧ P 3) ∧ P (-1)) ∨ ((P 1 ∧ P 2) ∧ P (-1) ∧ P (-2)) ∨
       (P 1 ∧ P (-1) ∧ P (-2) ∧ P (-3)) ∨ P (-1) ∧ P (-2) ∧ P (-3) ∧ P (-4)) ↔
      ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → P (j - k) := by
    intro P
    constructor
    · rintro (h | h | h | h | h)
      · refine ⟨0, by omega, by omega, fun j _ _ _ => ?_⟩
        have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp_all
      · refine ⟨1, by omega, by omega, fun j _ _ _ => ?_⟩
        have : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp_all
      · refine ⟨2, by omega, by omega, fun j _ _ _ => ?_⟩
        have : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp_all
      · refine ⟨3, by omega, by omega, fun j _ _ _ => ?_⟩
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp_all
      · refine ⟨4, by omega, by omega, fun j _ _ _ => ?_⟩
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp_all
    · rintro ⟨k, h0, h4, h⟩
      have c0 := h 0 (by omega) (by omega)
      have c1 := h 1 (by omega) (by omega)
      have c2 := h 2 (by omega) (by omega)
      have c3 := h 3 (by omega) (by omega)
      have c4 := h 4 (by omega) (by omega)
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  exact key (fun j => holds s (step p d j))

/-- A stone at p would complete five or more of s. -/
def Five (s : V) (p : Pt) : Prop :=
  ∃ d ∈ dirs, ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → holds s (step p d (j - k))

theorem fives_iff (s : V) (h : Sub s) (p : Pt) (hp : OnBoard p) : (fives s).test (idx p) = true ↔ Five s p := by
  unfold fives
  rw [axis_iff nb_dl nb_ur s _ h p hp, axis_iff nb_dr nb_ul s _ h p hp, axis_iff nb_d nb_u s _ h p hp, axis_iff nb_r nb_l s _ h p hp]
  have rev : ∀ d : Pt, (∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → holds s (step p (-d.1, -d.2) (j - k))) →
      ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → holds s (step p d (j - k)) := by
    rintro d ⟨k, h0, h4, h⟩
    refine ⟨4 - k, by omega, by omega, fun j a b c => ?_⟩
    have := h (4 - j) (by omega) (by omega) (by omega)
    rw [step_neg] at this
    rwa [show j - (4 - k) = -(4 - j - k) by omega]
  rw [test_zero]
  unfold Five
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Bool.false_eq_true, false_or]
  constructor
  · rintro (((h | h) | h) | h) <;> simp [h]
  · rintro (h | h | h | h | h | h | h | h)
    · simp [h]
    · simp [rev (1,0) h]
    · simp [h]
    · simp [rev (0,1) h]
    · simp [h]
    · simp [rev (1,1) h]
    · simp [h]
    · simp [rev (-1,1) (by simpa using h)]

end PenteCert
