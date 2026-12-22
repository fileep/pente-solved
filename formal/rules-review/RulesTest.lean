import PenteCert.Spec
/-! Evaluates the definitions of Spec.lean themselves. Only `Game.start`, `Game.play`, `Game.pass` and the Boolean
    forms below are run; the theorems say that the Boolean forms are the Spec definitions. -/
open Pente
namespace RT

structure St where
  a : Array (Option Side)      -- 361 entries, index 19*column + row
  w : Nat
  b : Nat
  turn : Side

def toGame (s : St) : Game where
  stone q := if 0 ≤ q.1 ∧ q.1 < 19 ∧ 0 ≤ q.2 ∧ q.2 < 19 then s.a.getD (19 * q.1 + q.2).toNat none else none
  pairs x := match x with | .white => s.w | .black => s.b
  turn := s.turn

def ptOf (i : Nat) : Pt := (((i / 19 : Nat) : Int), ((i % 19 : Nat) : Int))

def reify (g : Game) : St :=
  { a := Array.ofFn (n := 361) fun i => g.stone (ptOf i.val), w := g.pairs .white, b := g.pairs .black, turn := g.turn }

def Off (g : Game) : Prop := ∀ q, ¬ OnBoard q → g.stone q = none

theorem off_toGame (s : St) : Off (toGame s) := by
  intro q h; unfold OnBoard at h; unfold toGame; simp [h]

theorem toGame_reify (g : Game) (h : Off g) : toGame (reify g) = g := by
  cases g with
  | mk st pr tu =>
    unfold toGame reify
    congr 1
    · funext q
      simp only
      split
      · rename_i hq
        have hlt : (19 * q.1 + q.2).toNat < 361 := by omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
        simp only [hlt, dite_true, Option.getD_some]
        congr 1
        unfold ptOf; apply Prod.ext <;> simp only <;> omega
      · rename_i hq; exact (h q hq).symm
    · funext x; cases x <;> rfl

theorem off_play (g : Game) (h : Off g) (p : Pt) (hp : OnBoard p) : Off (g.play p) := by
  intro q hq
  unfold Game.play
  simp only
  split
  · rename_i e; subst e; exact absurd hp hq
  · split
    · rfl
    · exact h q hq

def stepS (s : St) (p : Pt) : St := reify ((toGame s).play p)
def passS (s : St) : St := reify (toGame s).pass

theorem stepS_spec (s : St) (p : Pt) (hp : OnBoard p) : toGame (stepS s p) = (toGame s).play p :=
  toGame_reify _ (off_play _ (off_toGame s) p hp)
theorem passS_spec (s : St) : toGame (passS s) = (toGame s).pass := toGame_reify _ (off_toGame s)

def startS : St := reify Game.start
theorem startS_spec : toGame startS = Game.start := toGame_reify _ (fun _ _ => rfl)

def onB (p : Pt) : Bool := decide (0 ≤ p.1) && decide (p.1 < 19) && decide (0 ≤ p.2) && decide (p.2 < 19)
theorem onB_iff (p : Pt) : onB p = true ↔ OnBoard p := by
  unfold onB OnBoard; simp [and_assoc]

def allEmptyB (g : Game) : Bool := (List.range 361).all fun i => (g.stone (ptOf i)).isNone
theorem allEmptyB_iff (g : Game) (h : Off g) : allEmptyB g = true ↔ ∀ q, g.stone q = none := by
  unfold allEmptyB
  simp only [List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none]
  constructor
  · intro a q
    by_cases o : OnBoard q
    · unfold OnBoard at o
      have := a (19 * q.1 + q.2).toNat (by omega)
      have e : ptOf (19 * q.1 + q.2).toNat = q := by unfold ptOf; apply Prod.ext <;> simp only <;> omega
      rwa [e] at this
    · exact h q o
  · intro a i _; exact a _

/-- Boolean form of `Legal`. -/
def legalB (g : Game) (p : Pt) : Bool := onB p && (g.stone p).isNone && (!allEmptyB g || decide (p = (9, 9)))
theorem legalB_iff (g : Game) (h : Off g) (p : Pt) : legalB g p = true ↔ Legal g p := by
  unfold legalB Legal
  rw [← onB_iff, ← allEmptyB_iff g h]
  cases onB p <;> cases allEmptyB g <;> simp

/-- Boolean form of `WinningMove`, with `g' = g.play p` computed once as a game. -/
def winB (g : Game) (p : Pt) : Bool :=
  let g' := g.play p
  (dirs.any fun d => (List.range 5).any fun k => (List.range 5).all fun j =>
    decide (g'.stone (step p d ((j : Int) - (k : Int))) = some g.turn)) || decide (5 ≤ g'.pairs g.turn)
theorem winB_iff (g : Game) (p : Pt) : winB g p = true ↔ WinningMove g p := by
  unfold winB WinningMove
  simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨d, hd, k, hk, h⟩
    refine ⟨d, hd, k, by omega, by omega, fun j a b => ?_⟩
    have := h j.toNat (by omega)
    rwa [show ((j.toNat : Nat) : Int) = j by omega] at this
  · rintro ⟨d, hd, k, a, b, h⟩
    refine ⟨d, hd, k.toNat, by omega, fun j hj => ?_⟩
    rw [show ((k.toNat : Nat) : Int) = k by omega]
    exact h j (by omega) (by omega)

/-- What the program prints is about Spec's own definitions. -/
theorem printed_legal (s : St) (p : Pt) : legalB (toGame s) p = true ↔ Legal (toGame s) p := legalB_iff _ (off_toGame s) p
theorem printed_win (s : St) (p : Pt) : winB (toGame s) p = true ↔ WinningMove (toGame s) p := winB_iff _ p

def ch : Option Side → Char | some .white => 'W' | some .black => 'B' | none => '.'
def sd : Side → String | .white => "W" | .black => "B"
def sideOf (s : String) : Side := if s == "W" then .white else .black
def show1 (s : St) : String := String.ofList (s.a.toList.map ch) ++ s!" {sd s.turn} {s.w} {s.b}"
def parse (b t w k : String) : St :=
  { a := (b.toList.map fun c => if c == 'W' then some .white else if c == 'B' then some .black else none).toArray,
    w := w.toNat!, b := k.toNat!, turn := sideOf t }
def ring : List Pt := (List.range 21).flatMap fun (c : Nat) => (List.range 21).map fun (r : Nat) => (((c : Int) - 1, (r : Int) - 1) : Pt)
def bitc (b : Bool) : Char := if b then '1' else '0'

#print axioms printed_legal
#print axioms printed_win
#print axioms stepS_spec
#print axioms passS_spec
#print axioms startS_spec
end RT
open RT

def main (args : List String) : IO Unit := do
  let h ← IO.FS.Handle.mk args[0]! .read
  let out ← IO.FS.Handle.mk args[1]! .write
  let mut s := startS
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    match (line.trimAscii.toString).splitOn " " with
    | ["S", b, t, w, k] => s := parse b t w k
    | ["G"] => s := startS; out.putStrLn (show1 s)
    | ["M", c, r] =>
      let p : Pt := (c.toInt!, r.toInt!)
      let g := toGame s
      let l := legalB g p
      let wn := if l then winB g p else false
      if l then s := stepS s p
      out.putStrLn (String.ofList [bitc l, bitc wn] ++ " " ++ show1 s)
    | ["X"] => s := passS s; out.putStrLn (show1 s)
    | ["Q"] =>
      let g := toGame s
      out.putStrLn (String.ofList (ring.map fun p => let l := legalB g p; if !l then '-' else if winB g p then 'w' else 'o'))
    | _ => out.putStrLn "?"
  out.flush
