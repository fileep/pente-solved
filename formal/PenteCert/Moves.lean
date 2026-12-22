import PenteCert.Abs
/-! The checker's `play` is the specification's move, and what a Black node's tests mean. -/
namespace PenteCert
open Pente V

theorem board_idx (q : Pt) (h : OnBoard q) : board.test (idx q) = true := by
  have f : ∀ x y : Fin 19, board.test (idx ((x.val : Int), (y.val : Int))) = true := by decide +kernel
  obtain ⟨x, y, rfl⟩ := fins q h
  exact f x y

/-- One side's stones after a move: `own` gains the point, `opp` loses the captured stones. -/
theorem holds_add (S : V) (p q : Pt) (hp : OnBoard p) : holds (S.or (one (idx p))) q ↔ holds S q ∨ q = p := by
  unfold holds
  rw [test_or, Bool.or_eq_true, test_one _ _ (idx_lt p hp), beq_iff_eq]
  constructor
  · rintro ⟨a, b | b⟩
    · exact .inl ⟨a, b⟩
    · exact .inr (idx_inj q p a hp b.symm)
  · rintro (⟨a, b⟩ | rfl)
    · exact ⟨a, .inl b⟩
    · exact ⟨hp, .inr rfl⟩

theorem holds_del {p : Pos} (h : Valid p) (s : Side) (m q : Pt) (hm : OnBoard m) (S : V) :
    holds (S.diff (captures (own p s) (own p s.other) (idx m)).1) q ↔
      holds S q ∧ ¬ ∃ d ∈ dirs, Captures (abs p) s m d ∧ (q = step m d 1 ∨ q = step m d 2) := by
  unfold holds
  by_cases a : OnBoard q
  · rw [test_diff _ _ _ (idx_lt q a)]
    have k : (captures (own p s) (own p s.other) (idx m)).1.test (idx q) = true ↔
        ∃ d ∈ dirs, Captures (abs p) s m d ∧ (q = step m d 1 ∨ q = step m d 2) := by
      rw [(captures_spec h s m hm).2]
      constructor
      · rintro ⟨d, hd, hc, e⟩
        have c := (captures_abs h s m d).1 hc
        exact ⟨d, hd, hc, e.imp (idx_inj _ _ a c.1.1) (idx_inj _ _ a c.2.1.1)⟩
      · rintro ⟨d, hd, hc, e⟩
        exact ⟨d, hd, hc, e.imp (congrArg idx) (congrArg idx)⟩
    rw [← k]; simp [a]
  · simp [a]

theorem sub_add (S : V) (p : Pt) (hp : OnBoard p) (h : Sub S) : Sub (S.or (one (idx p))) := by
  intro i hi
  rw [test_or, Bool.or_eq_true, test_one _ _ (idx_lt p hp), beq_iff_eq] at hi
  rcases hi with hi | rfl
  · exact h i hi
  · exact board_idx p hp

theorem sub_diff (S T : V) (h : Sub S) : Sub (S.diff T) := by
  intro i hi
  have l := test_lt _ _ hi
  rw [test_diff _ _ _ l] at hi; simp at hi; exact h i hi.1

/-- c is an empty cell of p. -/
def Empty (p : Pos) (c : Nat) : Prop := c < 361 ∧ (p.w.test (bit c) = false ∧ p.b.test (bit c) = false)

theorem empty_none {p : Pos} {c : Nat} (h : Empty p c) : (abs p).stone (pt c) = none := by
  rw [stone_none]
  obtain ⟨_, a, b⟩ := h
  rw [bit_pt] at a b
  exact ⟨fun x => (by rw [x.2] at a; cases a), fun x => (by rw [x.2] at b; cases b)⟩

theorem legal_empty {p : Pos} {c : Nat} (h : legal p c = true) : Empty p c := by
  unfold legal at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq, test_or, Bool.or_eq_false_iff] at h
  exact ⟨h.1.1, h.1.2⟩

theorem play_valid {p : Pos} (h : Valid p) {c : Nat} (hc : Empty p c) : Valid (play p c) := by
  have on := pt_on c hc.1
  obtain ⟨_, hw, hb⟩ := hc
  rw [bit_pt] at hw hb
  unfold play
  rw [bit_pt]
  split
  · refine ⟨sub_add _ _ on h.1, sub_diff _ _ h.2.1, ?_⟩
    rintro i ⟨a, b⟩
    simp only at a b
    rw [test_diff _ _ _ (test_lt _ _ b)] at b
    rw [test_or, test_one _ _ (idx_lt _ on)] at a
    simp at a b
    rcases a with a | rfl
    · exact h.2.2 i ⟨a, b.1⟩
    · rw [hb] at b; cases b.1
  · refine ⟨sub_diff _ _ h.1, sub_add _ _ on h.2.1, ?_⟩
    rintro i ⟨b, a⟩
    simp only at a b
    rw [test_diff _ _ _ (test_lt _ _ b)] at b
    rw [test_or, test_one _ _ (idx_lt _ on)] at a
    simp at a b
    rcases a with a | rfl
    · exact h.2.2 i ⟨b.1, a⟩
    · rw [hw] at b; cases b.1

theorem game_ext {g k : Game} (a : ∀ q s, g.stone q = some s ↔ k.stone q = some s) (b : ∀ s, g.pairs s = k.pairs s)
    (c : g.turn = k.turn) : g = k := by
  cases g; cases k
  congr
  · funext q; exact Option.ext (a q)
  · funext s; exact b s

theorem play_abs {p : Pos} (h : Valid p) {c : Nat} (hc : Empty p c) : abs (play p c) = (abs p).play (pt c) := by
  have on := pt_on c hc.1
  have emp := empty_none hc
  have v := play_valid h hc
  have opp : ∀ (g : Game) (m q : Pt), g.stone m = none → ((g.play m).stone q = some g.turn.other ↔
      g.stone q = some g.turn.other ∧ ¬ ∃ d ∈ dirs, Captures g g.turn m d ∧ (q = step m d 1 ∨ q = step m d 2)) := by
    intro g m q hm
    unfold Game.play
    simp only
    by_cases e : q = m
    · subst e; simp [hm, (other_ne g.turn).symm]
    · rw [ite_eq_right e]
      split
      · rename_i x; simp [x]
      · rename_i x; simp [x]
  apply game_ext
  · intro q s
    rw [stone_iff v]
    cases ht : p.turnW
    · have t : (abs p).turn = .black := by simp [abs, ht]
      cases s
      · have o := opp (abs p) (pt c) q emp
        rw [t] at o
        rw [show Side.white = Side.black.other from rfl, o, stone_iff h]
        have := holds_del h .black (pt c) q on p.w
        simpa [play, ht, own, Side.other, bit_pt] using this
      · have o := play_mover (abs p) (pt c) q
        rw [t] at o
        rw [o, stone_iff h]
        have := holds_add p.b (pt c) q on
        simpa [play, ht, own, bit_pt, or_comm] using this
    · have t : (abs p).turn = .white := by simp [abs, ht]
      cases s
      · have o := play_mover (abs p) (pt c) q
        rw [t] at o
        rw [o, stone_iff h]
        have := holds_add p.w (pt c) q on
        simpa [play, ht, own, bit_pt, or_comm] using this
      · have o := opp (abs p) (pt c) q emp
        rw [t] at o
        rw [show Side.black = Side.white.other from rfl, o, stone_iff h]
        have := holds_del h .white (pt c) q on p.b
        simpa [play, ht, own, Side.other, bit_pt] using this
  · intro s
    cases ht : p.turnW
    · have k := (captures_spec h .black (pt c) on).1
      cases s <;> simp_all [abs, play, cap, own, Side.other, Game.play, bit_pt]
    · have k := (captures_spec h .white (pt c) on).1
      cases s <;> simp_all [abs, play, cap, own, Side.other, Game.play, bit_pt]
  · cases ht : p.turnW <;> simp [abs, play, ht, Game.play, Side.other]

end PenteCert
