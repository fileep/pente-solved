import PenteCert.Geo
/-! A checker position as a game of the specification, and what `play`, `captures` and `winsAt` mean there. -/
namespace PenteCert
open Pente V

/-- Both sets lie on the board and share no point. -/
def Valid (p : Pos) : Prop := Sub p.w ∧ Sub p.b ∧ ∀ i, ¬ (p.w.test i = true ∧ p.b.test i = true)

def own (p : Pos) : Side → V | .white => p.w | .black => p.b
def cap (p : Pos) : Side → Nat | .white => p.capW | .black => p.capB

def abs (p : Pos) : Game where
  stone q := if holds p.w q then some .white else if holds p.b q then some .black else none
  pairs := cap p
  turn := if p.turnW then .white else .black

theorem Valid.sub {p : Pos} (h : Valid p) (s : Side) : Sub (own p s) := by cases s; exact h.1; exact h.2.1

theorem stone_iff {p : Pos} (h : Valid p) (q : Pt) (s : Side) : (abs p).stone q = some s ↔ holds (own p s) q := by
  have hd := h.2.2 (idx q)
  unfold abs own holds
  cases s <;> by_cases a : OnBoard q <;> by_cases b : p.w.test (idx q) = true <;> by_cases c : p.b.test (idx q) = true <;> simp_all

theorem stone_none {p : Pos} (q : Pt) : (abs p).stone q = none ↔ ¬ holds p.w q ∧ ¬ holds p.b q := by
  unfold abs
  by_cases a : holds p.w q <;> by_cases b : holds p.b q <;> simp [a, b]

theorem captures_abs {p : Pos} (h : Valid p) (s : Side) (q d : Pt) : Captures (abs p) s q d ↔
    holds (own p s.other) (step q d 1) ∧ holds (own p s.other) (step q d 2) ∧ holds (own p s) (step q d 3) := by
  unfold Captures; simp only [stone_iff h]

/-- `captures` restricted to the directions in `ds`. -/
def CapSpec (g : Game) (s : Side) (q : Pt) (ds : List Pt) (r : V × Nat) : Prop :=
  r.2 = ds.countP (fun d => Captures g s q d) ∧
  ∀ j, r.1.test j = true ↔ ∃ d ∈ ds, Captures g s q d ∧ (j = idx (step q d 1) ∨ j = idx (step q d 2))

theorem capDir_spec {p : Pos} (h : Valid p) (s : Side) (q : Pt) (hq : OnBoard q) {f : V → V} {d : Pt} (hf : Nb f d)
    (off : UInt64) (hm : (d, off) ∈ offs) (ds : List Pt) (r : V × Nat) (hr : CapSpec (abs p) s q ds r) :
    CapSpec (abs p) s q (d :: ds) (capDir f off (own p s) (own p s.other) (idx q) r) := by
  have t := (tri_iff hf (own p s) (own p s.other) (h.sub s) (h.sub s.other) q hq).trans (captures_abs h s q d).symm
  unfold capDir
  by_cases c : Captures (abs p) s q d
  · rw [ite_eq_left (t.2 c)]
    have c' := (captures_abs h s q d).1 c
    have nx : ∀ x, OnBoard x → OnBoard (step x d 1) → idx (step x d 1) = idx x + off := by
      intro x hx hy
      obtain ⟨a, b, rfl⟩ := fins x hx
      exact (geo_fin a b _ hm).1 hy
    have e1 := nx q hq c'.1.1
    have e2 := nx (step q d 1) c'.1.1 (by rw [step_step]; exact c'.2.1.1)
    rw [step_step] at e2
    have e2' : idx (step q d 2) = idx q + off + off := by rw [← e1]; exact e2
    constructor
    · simp [c, hr.1]
    · intro j
      simp only [test_or, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, hr.2 j]
      rw [test_one _ _ (by rw [← e1]; exact idx_lt _ c'.1.1), test_one _ _ (by rw [← e2']; exact idx_lt _ c'.2.1.1), ← e1]
      rw [show idx (step q d 1) + off = idx (step q d 2) by rw [e2', e1]]
      simp only [beq_iff_eq, c, true_and]
      constructor
      · rintro ((h | h) | h)
        · exact .inr h
        · exact .inl (.inl h.symm)
        · exact .inl (.inr h.symm)
      · rintro ((h | h) | h)
        · exact .inl (.inr h.symm)
        · exact .inr h.symm
        · exact .inl (.inl h)
  · rw [ite_eq_right (fun x => c (t.1 x))]
    constructor
    · simp [c, hr.1]
    · intro j; simp [c, hr.2 j]

theorem captures_spec {p : Pos} (h : Valid p) (s : Side) (q : Pt) (hq : OnBoard q) :
    CapSpec (abs p) s q dirs (captures (own p s) (own p s.other) (idx q)) := by
  unfold captures dirs
  have z : CapSpec (abs p) s q [] (zero, 0) := ⟨rfl, by intro j; simp [test_zero]⟩
  exact capDir_spec h s q hq nb_r _ (by decide) _ _ <| capDir_spec h s q hq nb_l _ (by decide) _ _ <|
    capDir_spec h s q hq nb_d _ (by decide) _ _ <| capDir_spec h s q hq nb_u _ (by decide) _ _ <|
    capDir_spec h s q hq nb_dr _ (by decide) _ _ <| capDir_spec h s q hq nb_ul _ (by decide) _ _ <|
    capDir_spec h s q hq nb_dl _ (by decide) _ _ <| capDir_spec h s q hq nb_ur _ (by decide) _ _ z

theorem capCells_iff {p : Pos} (h : Valid p) (s : Side) (q : Pt) (hq : OnBoard q) :
    (capCells (own p s) (own p s.other)).test (idx q) = true ↔ ∃ d ∈ dirs, Captures (abs p) s q d := by
  have t := fun {f : V → V} {d : Pt} (hf : Nb f d) =>
    (tri_iff hf (own p s) (own p s.other) (h.sub s) (h.sub s.other) q hq).trans (captures_abs h s q d).symm
  unfold capCells dirs
  simp only [test_or, Bool.or_eq_true, t nb_r, t nb_l, t nb_d, t nb_u, t nb_dr, t nb_ul, t nb_dl, t nb_ur,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]

/-- The point of raw cell c. -/
def pt (c : Nat) : Pt := ((c % 19 : Nat), (c / 19 : Nat))

theorem pt_on (c : Nat) (h : c < 361) : OnBoard (pt c) := by unfold pt OnBoard; simp only; omega
theorem bit_pt (c : Nat) : bit c = idx (pt c) := by unfold bit idx pt; simp only; congr 1; omega
theorem pt_surj (p : Pt) (h : OnBoard p) : ∃ c, c < 361 ∧ pt c = p := by
  unfold OnBoard at h
  refine ⟨(19 * p.2 + p.1).toNat, by omega, ?_⟩
  unfold pt; apply Prod.ext <;> simp only <;> omega

theorem step_self (p d : Pt) : step p d 0 = p := by unfold step; simp
theorem step_ne (p : Pt) (d : Pt) (hd : d ∈ dirs) (k : Int) (hk : k ≠ 0) : step p d k ≠ p := by
  intro h
  have a := congrArg Prod.fst h; have b := congrArg Prod.snd h
  unfold step at a b; unfold dirs at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at a b <;> omega

theorem other_ne (s : Side) : s.other ≠ s := by cases s <;> decide

/-- The mover's stones after a move: the old ones and the new one. -/
theorem play_mover (g : Game) (p q : Pt) : (g.play p).stone q = some g.turn ↔ q = p ∨ g.stone q = some g.turn := by
  unfold Game.play
  simp only
  by_cases e : q = p
  · simp [e]
  · simp only [e, ite_false, false_or]
    split
    · rename_i h
      obtain ⟨d, _, hc, hq⟩ := h
      have : g.stone q = some g.turn.other := by rcases hq with rfl | rfl; exact hc.1; exact hc.2.1
      simp [this, other_ne]
    · rfl

/-- A winning move in terms of the position before it. -/
theorem winning_iff (g : Game) (p : Pt) : WinningMove g p ↔
    (∃ d ∈ dirs, ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧ ∀ j : Int, 0 ≤ j → j ≤ 4 → j ≠ k → g.stone (step p d (j - k)) = some g.turn) ∨
    5 ≤ g.pairs g.turn + dirs.countP (fun d => Captures g g.turn p d) := by
  unfold WinningMove
  refine or_congr ?_ (by simp [Game.play])
  constructor
  · rintro ⟨d, hd, k, a, b, h⟩
    refine ⟨d, hd, k, a, b, fun j x y z => ?_⟩
    rcases (play_mover g p _).1 (h j x y) with e | e
    · exact absurd e (step_ne p d hd _ (by omega))
    · exact e
  · rintro ⟨d, hd, k, a, b, h⟩
    refine ⟨d, hd, k, a, b, fun j x y => (play_mover g p _).2 ?_⟩
    by_cases e : j = k
    · left; rw [e, Int.sub_self, step_self]
    · exact .inr (h j x y e)

theorem winsAt_iff {p : Pos} (h : Valid p) (c : Nat) (hc : c < 361) :
    winsAt (own p (abs p).turn) (own p (abs p).turn.other) (cap p (abs p).turn) (bit c) = true ↔ WinningMove (abs p) (pt c) := by
  rw [winning_iff, bit_pt]
  unfold winsAt
  rw [(captures_spec h _ _ (pt_on c hc)).1]
  simp only [Bool.or_eq_true, decide_eq_true_eq, fives_iff _ (h.sub _) _ (pt_on c hc), Five, stone_iff h]
  rw [or_comm]
  exact Iff.rfl

theorem word_bits (x : V) (i : UInt64) (h : i < 64) :
    (x.test i = ((x.a >>> i) &&& 1 == 1)) ∧ (x.test (i + 64) = ((x.b >>> i) &&& 1 == 1)) ∧ (x.test (i + 128) = ((x.c >>> i) &&& 1 == 1)) ∧
    (x.test (i + 192) = ((x.d >>> i) &&& 1 == 1)) ∧ (x.test (i + 256) = ((x.e >>> i) &&& 1 == 1)) ∧ (x.test (i + 320) = ((x.f >>> i) &&& 1 == 1)) := by
  simp only [test, word]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem word_zero (a : UInt64) (h : ∀ i : UInt64, i < 64 → ((a >>> i) &&& 1 == 1) = false) : a = 0 := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have := h (UInt64.ofNat n) (by rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']; have : (64 : UInt64).toNat = 64 := by decide
                                 omega)
  rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toBitVec_inj] at this
  have hm : n % 2^64 % 64 = n := by omega
  by_cases c : a.toBitVec.getLsbD n = true
  · exfalso; apply this
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm]
    by_cases k0 : k = 0
    · subst k0; simpa [BitVec.getLsbD_eq_getElem, hn] using c
    · simp [k0]
  · simpa using c

theorem nonzero_bit (x : V) (h : x.isZero = false) : ∃ i, x.test i = true := by
  apply Classical.byContradiction
  intro hn
  have hn : ∀ i, x.test i = false := fun i => by
    cases e : x.test i
    · rfl
    · exact absurd ⟨i, e⟩ hn
  have z := fun (a : UInt64) (k : UInt64) (hk : ∀ i : UInt64, i < 64 → x.test (i + k) = ((a >>> i) &&& 1 == 1)) =>
    word_zero a (fun i hi => by rw [← hk i hi]; exact hn _)
  have a := z x.a 0 (fun i hi => by rw [UInt64.add_zero]; exact (word_bits x i hi).1)
  have b := z x.b 64 (fun i hi => (word_bits x i hi).2.1)
  have c := z x.c 128 (fun i hi => (word_bits x i hi).2.2.1)
  have d := z x.d 192 (fun i hi => (word_bits x i hi).2.2.2.1)
  have e := z x.e 256 (fun i hi => (word_bits x i hi).2.2.2.2.1)
  have f := z x.f 320 (fun i hi => (word_bits x i hi).2.2.2.2.2)
  unfold isZero at h
  rw [a, b, c, d, e, f] at h
  revert h; decide

theorem board_fin : ∀ n : Fin 384, board.test (UInt64.ofNat n.val) = true →
    n.val % 20 < 19 ∧ n.val / 20 < 19 := by decide +kernel

theorem board_pt (i : UInt64) (h : board.test i = true) : ∃ q, OnBoard q ∧ idx q = i := by
  have hl := test_lt _ _ h
  rw [UInt64.lt_iff_toNat_lt] at hl
  have : (384 : UInt64).toNat = 384 := by decide
  have hh := board_fin ⟨i.toNat, by omega⟩ (by simpa using h)
  simp only at hh
  refine ⟨((i.toNat % 20 : Nat), (i.toNat / 20 : Nat)), ?_, ?_⟩
  · unfold OnBoard; simp only; omega
  · apply UInt64.toNat_inj.1
    rw [idx_toNat _ (by unfold OnBoard; simp only; omega)]; simp only; omega

theorem legal_iff {p : Pos} (h : Valid p) (c : Nat) : legal p c = true → c < 361 ∧ Legal (abs p) (pt c) := by
  unfold legal
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, test_or, Bool.or_eq_false_iff]
  rintro ⟨⟨hc, hw, hb⟩, hz⟩
  refine ⟨hc, pt_on c hc, (stone_none _).2 ⟨?_, ?_⟩, ?_⟩
  · intro x; rw [bit_pt] at hw; rw [x.2] at hw; cases hw
  · intro x; rw [bit_pt] at hb; rw [x.2] at hb; cases hb
  · intro he
    rcases hz with rfl | hz
    · rfl
    · exfalso
      obtain ⟨i, hi⟩ := nonzero_bit _ hz
      rw [test_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · obtain ⟨q, hq, rfl⟩ := board_pt i (h.1 i hi)
        exact ((stone_none q).1 (he q)).1 ⟨hq, hi⟩
      · obtain ⟨q, hq, rfl⟩ := board_pt i (h.2.1 i hi)
        exact ((stone_none q).1 (he q)).2 ⟨hq, hi⟩

theorem abs_pass (p : Pos) : abs (pass p) = (abs p).pass := by
  unfold pass Game.pass abs
  cases h : p.turnW <;> simp [Side.other] <;> (funext s; cases s <;> rfl)

theorem valid_pass {p : Pos} (h : Valid p) : Valid (pass p) := h

end PenteCert
