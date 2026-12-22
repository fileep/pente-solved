import PenteCert.Spec
/-! The 8 symmetries of the board: a won position stays won when the board is mirrored or turned. -/
namespace Pente

def flipX (p : Pt) : Pt := (18 - p.1, p.2)
def swap (p : Pt) : Pt := (p.2, p.1)

/-- What is needed of a reflection: it is its own inverse, keeps the board and the centre, and maps lines to lines. -/
structure Refl (σ : Pt → Pt) (τ : Pt → Pt) : Prop where
  inv : ∀ p, σ (σ p) = p
  board : ∀ p, OnBoard p → OnBoard (σ p)
  centre : σ (9, 9) = (9, 9)
  line : ∀ p d k, σ (step p d k) = step (σ p) (τ d) k
  perm : (dirs.map τ).Perm dirs
  tinv : ∀ d, τ (τ d) = d

theorem flipX_refl : Refl flipX (fun d => (-d.1, d.2)) where
  inv p := by unfold flipX; apply Prod.ext <;> simp; omega
  board p h := by unfold flipX OnBoard at *; simp only; omega
  centre := by decide
  line p d k := by unfold flipX step; apply Prod.ext <;> simp [Int.mul_neg]; omega
  perm := by decide
  tinv d := by simp

theorem swap_refl : Refl swap swap where
  inv p := rfl
  board p h := by unfold swap OnBoard at *; simp only; omega
  centre := rfl
  line p d k := rfl
  perm := by decide
  tinv d := rfl

/-- The game seen through σ. -/
def Game.map (σ : Pt → Pt) (g : Game) : Game := { g with stone := fun q => g.stone (σ q) }

variable {σ τ : Pt → Pt}

theorem Refl.eq_iff (h : Refl σ τ) (p q : Pt) : σ p = q ↔ p = σ q :=
  ⟨fun e => by rw [← e, h.inv], fun e => by rw [e, h.inv]⟩

theorem Refl.mem (h : Refl σ τ) (d : Pt) (hd : d ∈ dirs) : τ d ∈ dirs := h.perm.mem_iff.1 (List.mem_map_of_mem hd)

theorem captures_map (h : Refl σ τ) (g : Game) (s : Side) (p d : Pt) :
    Captures (g.map σ) s p d ↔ Captures g s (σ p) (τ d) := by
  unfold Captures Game.map; simp only [h.line]

theorem count_map (h : Refl σ τ) (g : Game) (s : Side) (p : Pt) :
    dirs.countP (fun d => Captures (g.map σ) s p d) = dirs.countP (fun d => Captures g s (σ p) d) := by
  rw [← h.perm.countP_eq, List.countP_map]
  congr 1; funext d; simp [captures_map h, h.tinv]

theorem play_map (h : Refl σ τ) (g : Game) (p : Pt) : (g.map σ).play p = (g.play (σ p)).map σ := by
  unfold Game.play
  simp only [count_map h]
  unfold Game.map
  congr 1
  funext q
  have e : (q = p) ↔ (σ q = σ p) := ⟨congrArg σ, fun e => by rw [← h.inv q, e, h.inv]⟩
  have c : (∃ d ∈ dirs, Captures (Game.map σ g) g.turn p d ∧ (q = step p d 1 ∨ q = step p d 2)) ↔
      (∃ d ∈ dirs, Captures g g.turn (σ p) d ∧ (σ q = step (σ p) d 1 ∨ σ q = step (σ p) d 2)) := by
    constructor
    · rintro ⟨d, hd, hc, hq⟩
      refine ⟨τ d, h.mem d hd, (captures_map h _ _ _ _).1 hc, ?_⟩
      rcases hq with rfl | rfl
      · exact .inl (h.line _ _ _)
      · exact .inr (h.line _ _ _)
    · rintro ⟨d, hd, hc, hq⟩
      refine ⟨τ d, h.mem d hd, (captures_map h _ _ _ _).2 (by rw [h.tinv]; exact hc), ?_⟩
      rcases hq with e | e
      · left; rw [h.eq_iff, h.line, h.inv] at e; exact e
      · right; rw [h.eq_iff, h.line, h.inv] at e; exact e
  unfold Game.map at c
  simp only [e, c]

theorem winning_map (h : Refl σ τ) (g : Game) (p : Pt) : WinningMove (g.map σ) p ↔ WinningMove g (σ p) := by
  unfold WinningMove
  rw [play_map h]
  unfold Game.map
  simp only [h.line]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨d, hd, r⟩; exact ⟨τ d, h.mem d hd, r⟩
  · rintro ⟨d, hd, r⟩; exact ⟨τ d, h.mem d hd, by simpa only [h.tinv] using r⟩

theorem legal_map (h : Refl σ τ) (g : Game) (p : Pt) : Legal (g.map σ) p ↔ Legal g (σ p) := by
  unfold Legal Game.map
  simp only
  refine and_congr ⟨h.board p, fun x => by have := h.board _ x; rwa [h.inv] at this⟩ (and_congr Iff.rfl ?_)
  constructor
  · intro a b; rw [a (fun q => b _), h.centre]
  · intro a b
    have := a (fun q => by have := b (σ q); rwa [h.inv] at this)
    rw [h.eq_iff, h.centre] at this; exact this

theorem wins_map (h : Refl σ τ) {g : Game} (w : WhiteWins g) : WhiteWins (g.map σ) := by
  induction w with
  | win g p t l x =>
    exact .win _ (σ p) t ((legal_map h _ _).2 (by rwa [h.inv])) ((winning_map h _ _).2 (by rwa [h.inv]))
  | move g p t l x _ ih =>
    refine .move _ (σ p) t ((legal_map h _ _).2 (by rwa [h.inv])) (fun y => x (by have := (winning_map h _ _).1 y; rwa [h.inv] at this)) ?_
    rw [play_map h, h.inv]; exact ih
  | reply g t a _ _ ih1 ih2 =>
    refine .reply _ t (fun p l y => a _ ((legal_map h _ _).1 l) ((winning_map h _ _).1 y)) (fun p l => ?_) ih2
    rw [play_map h]; exact ih1 _ ((legal_map h _ _).1 l)

/-- Symmetry s of the file format: mirror if s ≥ 4, then s mod 4 quarter turns. -/
def sym (s : Nat) (p : Pt) : Pt :=
  let p := if 4 ≤ s then flipX p else p
  let r := fun p => flipX (swap p)
  match s % 4 with
  | 0 => p | 1 => r p | 2 => r (r p) | _ => r (r (r p))

theorem wins_sym (s : Nat) {g : Game} (w : WhiteWins g) : WhiteWins (g.map (sym s)) := by
  have r : ∀ {g : Game}, WhiteWins g → WhiteWins (g.map fun p => flipX (swap p)) :=
    fun w => wins_map swap_refl (wins_map flipX_refl w)
  have m : ∀ {g : Game}, WhiteWins g → WhiteWins (g.map fun p => if 4 ≤ s then flipX p else p) := by
    intro g w; split
    · exact wins_map flipX_refl w
    · exact w
  have e : ∃ k, s % 4 = k ∧ k < 4 := ⟨_, rfl, by omega⟩
  obtain ⟨k, hk, h4⟩ := e
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have := m w; simpa only [Game.map, sym, hk] using this
  · have := m (r w); simpa only [Game.map, sym, hk] using this
  · have := m (r (r w)); simpa only [Game.map, sym, hk] using this
  · have := m (r (r (r w))); simpa only [Game.map, sym, hk] using this

theorem flipX_board (p : Pt) : OnBoard (flipX p) ↔ OnBoard p := by unfold flipX OnBoard; simp only; omega
theorem swap_board (p : Pt) : OnBoard (swap p) ↔ OnBoard p := by unfold swap OnBoard; simp only; omega

theorem sym_board (s : Nat) (p : Pt) : OnBoard (sym s p) ↔ OnBoard p := by
  unfold sym
  simp only
  split <;> split <;> simp only [flipX_board, swap_board]

end Pente
