import PenteCert.Spec
/-! What `WhiteWins` means, checked against a separate game with a referee that knows results: a win for the mover, a
    draw on a full board, a draw after two passes in a row, no move after the end. -/
open Pente
namespace Ref

inductive Res | white | black | draw
inductive Act | stone (p : Pt) | pass
structure St where
  g : Game
  passes : Nat
  over : Option Res

def won : Side → Res | .white => .white | .black => .black
def Full (g : Game) : Prop := ∀ p, OnBoard p → g.stone p ≠ none

open Classical in
noncomputable def St.next (s : St) : Act → St
  | .stone p => ⟨s.g.play p, 0,
      if WinningMove s.g p then some (won s.g.turn) else if Full (s.g.play p) then some .draw else none⟩
  | .pass => ⟨s.g.pass, s.passes + 1, if 2 ≤ s.passes + 1 then some .draw else none⟩

def St.Ok (s : St) : Act → Prop
  | .stone p => Legal s.g p
  | .pass => True

/-- A play: White follows σ, Black does anything allowed, nothing changes after the end. -/
structure Play (σ : Game → Pt) (s : Nat → St) : Prop where
  start : s 0 = ⟨Game.start, 0, none⟩
  ended : ∀ n, (s n).over ≠ none → s (n+1) = s n
  white : ∀ n, (s n).over = none → (s n).g.turn = .white → s (n+1) = (s n).next (.stone (σ (s n).g))
  black : ∀ n, (s n).over = none → (s n).g.turn = .black → ∃ a, (s n).Ok a ∧ s (n+1) = (s n).next a

def WinsIn : Nat → Game → Prop
  | 0, _ => False
  | n+1, g => (g.turn = .white ∧ ∃ p, Legal g p ∧ (WinningMove g p ∨ ¬ WinningMove g p ∧ WinsIn n (g.play p))) ∨
      (g.turn = .black ∧ (∀ p, Legal g p → ¬ WinningMove g p ∧ WinsIn n (g.play p)) ∧ WinsIn n g.pass)

theorem mono1 : ∀ n g, WinsIn n g → WinsIn (n+1) g
  | 0, _, h => h.elim
  | n+1, g, h => by
    rcases h with ⟨t, p, l, h⟩ | ⟨t, h, hp⟩
    · refine .inl ⟨t, p, l, ?_⟩
      rcases h with h | ⟨a, b⟩
      · exact .inl h
      · exact .inr ⟨a, mono1 n _ b⟩
    · exact .inr ⟨t, fun p l => ⟨(h p l).1, mono1 n _ (h p l).2⟩, mono1 n _ hp⟩
theorem mono {n m : Nat} {g : Game} (h : WinsIn n g) (hm : n ≤ m) : WinsIn m g := by
  induction hm with
  | refl => exact h
  | step _ ih => exact mono1 _ _ ih

def cell (i : Nat) : Pt := (((i / 19 : Nat) : Int), ((i % 19 : Nat) : Int))
theorem cell_surj (p : Pt) (h : OnBoard p) : ∃ i, i < 361 ∧ cell i = p := by
  unfold OnBoard at h
  refine ⟨(19 * p.1 + p.2).toNat, by omega, ?_⟩
  unfold cell; apply Prod.ext <;> simp only <;> omega

/-- `WhiteWins` gives a win within a fixed number of turns. -/
theorem bounded {g : Game} (w : WhiteWins g) : ∃ n, WinsIn n g := by
  induction w with
  | win g p t l x => exact ⟨1, .inl ⟨t, p, l, .inl x⟩⟩
  | move g p t l x _ ih => obtain ⟨n, ih⟩ := ih; exact ⟨n+1, .inl ⟨t, p, l, .inr ⟨x, ih⟩⟩⟩
  | reply g t a _ _ ih1 ih2 =>
    obtain ⟨m, hm⟩ := ih2
    have : ∀ k, ∃ n, ∀ i, i < k → Legal g (cell i) → WinsIn n (g.play (cell i)) := by
      intro k
      induction k with
      | zero => exact ⟨0, fun i h => by omega⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        by_cases l : Legal g (cell k)
        · obtain ⟨n', hn'⟩ := ih1 _ l
          refine ⟨n + n', fun i hi li => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact mono (hn i h li) (by omega)
          · exact mono hn' (by omega)
        · refine ⟨n, fun i hi li => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact hn i h li
          · exact absurd li l
    obtain ⟨n, hn⟩ := this 361
    refine ⟨n + m + 1, .inr ⟨t, fun p l => ⟨a p l, ?_⟩, mono hm (by omega)⟩⟩
    obtain ⟨i, hi, rfl⟩ := cell_surj p l.1
    exact mono (hn i hi l) (by omega)

/-- And back: nothing is lost. -/
theorem unbounded : ∀ n g, WinsIn n g → WhiteWins g
  | 0, _, h => h.elim
  | n+1, g, h => by
    rcases h with ⟨t, p, l, h | ⟨a, b⟩⟩ | ⟨t, h, hp⟩
    · exact .win g p t l h
    · exact .move g p t l a (unbounded n _ b)
    · exact .reply g t (fun p l => (h p l).1) (fun p l => unbounded n _ (h p l).2) (unbounded n _ hp)

theorem not_full {n : Nat} {g : Game} (h : WinsIn n g) : ¬ Full g := by
  have W : ∀ n g, g.turn = .white → WinsIn n g → ¬ Full g := by
    intro n g t h f
    cases n with
    | zero => exact h
    | succ n => rcases h with ⟨_, p, l, _⟩ | ⟨t', _⟩
                · exact f p l.1 l.2.1
                · rw [t] at t'; cases t'
  cases n with
  | zero => exact h.elim
  | succ n =>
    rcases h with h | ⟨t, _, hp⟩
    · exact W (n+1) g h.1 (.inl h)
    · exact W n g.pass (by simp [Game.pass, t, Side.other]) hp

theorem full_never_won (g : Game) (f : Full g) : ¬ WhiteWins g := fun w => by
  obtain ⟨_, h⟩ := bounded w; exact not_full h f
theorem black_mate_never_won (g : Game) (t : g.turn = .black) (p : Pt) (l : Legal g p) (x : WinningMove g p) : ¬ WhiteWins g := by
  intro w; cases w with
  | win _ _ t' => rw [t] at t'; cases t'
  | move _ _ t' => rw [t] at t'; cases t'
  | reply _ _ a => exact a p l x

def Good (g : Game) (p : Pt) : Prop :=
  Legal g p ∧ (WinningMove g p ∨ ¬ WinningMove g p ∧ ∀ m, WinsIn (m+1) g → WinsIn m (g.play p))

theorem least (P : Nat → Prop) : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m, a, b⟩ := e; exact ih m a b
    · exact ⟨n, h, fun m hm => Nat.le_of_not_lt fun l => e ⟨m, l, hm⟩⟩

theorem good_exists {n : Nat} {g : Game} (t : g.turn = .white) (h : WinsIn n g) : ∃ p, Good g p := by
  obtain ⟨k, hk, hmin⟩ := least (fun n => WinsIn n g) n h
  cases k with
  | zero => exact hk.elim
  | succ k =>
    rcases hk with ⟨_, p, l, x | ⟨x, y⟩⟩ | ⟨t', _⟩
    · exact ⟨p, l, .inl x⟩
    · exact ⟨p, l, .inr ⟨x, fun m hm => mono y (by have := hmin (m+1) hm; omega)⟩⟩
    · rw [t] at t'; cases t'

open Classical in
noncomputable def strat (g : Game) : Pt := if h : ∃ p, Good g p then h.choose else (9, 9)
theorem strat_good {n : Nat} {g : Game} (t : g.turn = .white) (h : WinsIn n g) : Good g (strat g) := by
  have e := good_exists t h
  unfold strat; rw [dite_eq_left e]; exact e.choose_spec

/-- Going on: not over, White can win within n turns, and no two passes can follow each other. -/
def Live (n : Nat) (t : St) : Prop :=
  t.over = none ∧ WinsIn n t.g ∧ (t.g.turn = .white ∧ t.passes ≤ 1 ∨ t.g.turn = .black ∧ t.passes = 0)

theorem step_live (s : Nat → St) (P : Play strat s) (n i : Nat) (h : Live (n+1) (s i)) :
    (s (i+1)).over = some .white ∨ Live n (s (i+1)) := by
  obtain ⟨ho, hw, hp⟩ := h
  rcases hp with ⟨t, hp⟩ | ⟨t, hp⟩
  · rw [P.white i ho t]
    obtain ⟨l, h⟩ := strat_good t hw
    unfold St.next Live
    simp only
    rcases h with x | ⟨x, y⟩
    · left; rw [ite_eq_left x, t]; rfl
    · have y := y n hw
      right; rw [ite_eq_right x, ite_eq_right (not_full y)]
      exact ⟨rfl, y, .inr ⟨by simp [Game.play, t, Side.other], by trivial⟩⟩
  · obtain ⟨a, ok, e⟩ := P.black i ho t
    rw [e]
    rcases hw with ⟨t', _⟩ | ⟨_, h, hpass⟩
    · rw [t] at t'; cases t'
    · right
      cases a with
      | stone p =>
        have k := h p ok
        unfold St.next Live
        simp only
        rw [ite_eq_right k.1, ite_eq_right (not_full k.2)]
        exact ⟨rfl, k.2, .inl ⟨by simp [Game.play, t, Side.other], by omega⟩⟩
      | pass =>
        unfold St.next Live
        simp only
        rw [hp, ite_eq_right (by omega)]
        exact ⟨rfl, hpass, .inl ⟨by simp [Game.pass, t, Side.other], by omega⟩⟩

/-- If `PenteIsAWinForWhiteAnyPass` holds, there are one strategy σ for White and one number N such that in every play
    against σ the referee declares White the winner within N turns (passes counted), and σ's moves are always legal. -/
theorem meaning (w : PenteIsAWinForWhiteAnyPass) : ∃ (σ : Game → Pt) (N : Nat), ∀ s, Play σ s →
    (∃ n, n ≤ N ∧ (s n).over = some .white) ∧
    (∀ n, (s n).over = none ∨ (s n).over = some .white) ∧
    (∀ n, (s n).over = none → (s n).g.turn = .white → Legal (s n).g (σ (s n).g)) := by
  obtain ⟨N, hN⟩ := bounded w
  refine ⟨strat, N, fun s P => ?_⟩
  have L0 : Live N (s 0) := by rw [P.start]; exact ⟨rfl, hN, .inl ⟨rfl, Nat.zero_le _⟩⟩
  have inv : ∀ i, (s i).over = some .white ∨ ∃ n, Live n (s i) := by
    intro i; induction i with
    | zero => exact .inr ⟨N, L0⟩
    | succ i ih =>
      rcases ih with h | ⟨n, h⟩
      · left; rw [P.ended i (by rw [h]; simp)]; exact h
      · cases n with
        | zero => exact h.2.1.elim
        | succ n => exact (step_live s P n i h).imp id (fun h => ⟨n, h⟩)
  refine ⟨?_, fun i => ?_, fun i ho t => ?_⟩
  · have T : ∀ n i, Live n (s i) → ∃ j, j ≤ i + n ∧ (s j).over = some .white := by
      intro n; induction n with
      | zero => intro i h; exact h.2.1.elim
      | succ n ih =>
        intro i h
        rcases step_live s P n i h with h | h
        · exact ⟨i+1, by omega, h⟩
        · obtain ⟨j, a, b⟩ := ih _ h; exact ⟨j, by omega, b⟩
    obtain ⟨j, a, b⟩ := T N 0 L0; exact ⟨j, by omega, b⟩
  · rcases inv i with h | ⟨_, h⟩
    · exact .inr h
    · exact .inl h.1
  · rcases inv i with h | ⟨_, h⟩
    · rw [ho] at h; cases h
    · exact (strat_good t h.2.1).1

/-- The stronger claim contains the weaker one. -/
theorem any_pass_implies (w : PenteIsAWinForWhiteAnyPass) : PenteIsAWinForWhite := by
  intro p hp
  cases w with
  | win _ q _ l x =>
    exfalso
    have c : q = (9, 9) := l.2.2 (fun _ => rfl)
    subst c
    rcases x with ⟨d, hd, k, a, b, h⟩ | x
    · have h0 := h 0 (by omega) (by omega); have h4 := h 4 (by omega) (by omega)
      have E : ∀ z, (Game.start.play (9, 9)).stone z = some .white → z = (9, 9) := by
        intro z hz
        by_cases e : z = (9, 9)
        · exact e
        · exfalso; unfold Game.play at hz; simp only [e, ite_false] at hz
          split at hz <;> cases hz
      have e0 := E _ h0; have e4 := E _ h4
      have f0 := congrArg Prod.fst e0; have g0 := congrArg Prod.snd e0
      have f4 := congrArg Prod.fst e4; have g4 := congrArg Prod.snd e4
      unfold step at f0 g0 f4 g4; unfold dirs at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at f0 g0 f4 g4 <;> omega
    · revert x; simp [Game.play, Game.start, dirs, Captures, List.countP, List.countP.go]
  | move _ q _ l _ w =>
    have c : q = (9, 9) := l.2.2 (fun _ => rfl)
    subst c
    cases w with
    | win _ _ t => simp [Game.play, Game.start, Side.other] at t
    | move _ _ t => simp [Game.play, Game.start, Side.other] at t
    | reply _ _ _ r _ => exact r p hp
  | reply _ t => simp [Game.start] at t

#print axioms meaning
#print axioms any_pass_implies
#print axioms unbounded
#print axioms full_never_won
end Ref
