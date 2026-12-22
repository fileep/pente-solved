import PenteCert.Sound
/-! Checking the files in parallel lanes.

    `checkAll` reads the files one after another, each allowed to use the roots of the files before it. Here each file
    is checked on its own, given only a list of positions it may assume (`ks`, one list per file: the main program
    passes the positions the file itself says it assumes). The lanes can do this in any order and at the same time.
    The results are then joined in file order: a file counts only if every position it was allowed to assume is the
    root of an earlier file that counted. A wrong assumption list can only make a file fail, never pass wrongly.
    The theorems below give the same conclusions as `pente_solved` and `pente_solved_any_pass`. -/
namespace PenteCert
open Pente

/-- Joins the per-file results (assumed positions, verdict) in file order. -/
def joinLanes : List (Array Pos × Option (List Nat × Pos × Nat)) → Array Pos → Option (Array Pos)
  | [], known => some known
  | (k, r) :: rs, known =>
    match r with
    | none => none
    | some (_, root, _) => if k.toList.all (known.contains ·) then joinLanes rs (known.push root) else none

/-- The lanes check: file i checked with the assumed positions `ks[i]`, then the results joined. Files beyond the
    length of `ks` are not checked and add nothing. -/
def checkLanes (fs : List ByteArray) (ks : List (Array Pos)) : Option (Array Pos) :=
  joinLanes (List.zipWith (fun k f => (k, checkFile k f)) ks fs) #[]

theorem joinLanes_sound : ∀ (fs : List ByteArray) (ks : List (Array Pos)) (known out : Array Pos),
    (∀ a ∈ known, Won a) → joinLanes (List.zipWith (fun k f => (k, checkFile k f)) ks fs) known = some out →
    ∀ a ∈ out, Won a
  | [], ks, known, out, hk, h => by
    cases ks <;> simp [joinLanes] at h <;> (subst h; exact hk)
  | _ :: _, [], known, out, hk, h => by
    simp [joinLanes] at h; subst h; exact hk
  | f :: fs, k :: ks, known, out, hk, h => by
    simp only [List.zipWith_cons_cons, joinLanes] at h
    split at h
    · cases h
    · rename_i ms root n hf
      split at h
      · rename_i hall
        have hkw : ∀ a ∈ k, Won a := by
          intro a ha
          have m : a ∈ k.toList := by simpa using ha
          exact hk a (Array.contains_iff_mem.1 (List.all_eq_true.1 hall a m))
        refine joinLanes_sound fs ks _ out ?_ h
        intro a hm
        rcases Array.mem_push.1 hm with x | rfl
        · exact hk a x
        · exact (checkFile_sound k hkw f ms _ n hf).1
      · cases h

/-- MAIN THEOREM, lanes form: as `pente_solved`, with the files checked in parallel lanes. -/
theorem pente_solved_lanes (fs : List ByteArray) (ks : List (Array Pos)) (out : Array Pos)
    (h : checkLanes fs ks = some out) (hc : coversAll out = true) : PenteIsAWinForWhite :=
  solved_of_won out (joinLanes_sound fs ks #[] out (by simp) h) hc

/-- The stronger theorem, lanes form: as `pente_solved_any_pass`. -/
theorem pente_solved_any_pass_lanes (fs : List ByteArray) (ks : List (Array Pos)) (out : Array Pos)
    (h : checkLanes fs ks = some out) (hs : startPos ∈ out) : PenteIsAWinForWhiteAnyPass := by
  have := joinLanes_sound fs ks #[] out (by simp) h startPos hs
  unfold Won at this
  rw [start_abs] at this; exact this

/-- White's first move: if the position after White's stone on the centre (`opened`, Black to move) is won, the empty
    board is won. The centre is a legal first move and does not win at once, so `WhiteWins.move` applies. -/
theorem start_of_opened (w : Won opened) : WhiteWins Game.start := by
  have hl : legal startPos 180 = true := by decide +kernel
  obtain ⟨hc, lm⟩ := legal_iff start_valid 180 hl
  have wi := winsAt_iff start_valid 180 hc
  rw [turn_white (p := startPos) rfl] at wi
  have nw : winsAt (own startPos .white) (own startPos Side.white.other) (cap startPos .white) (bit 180) = false := by
    decide +kernel
  have e : abs opened = (abs startPos).play (pt 180) := play_abs start_valid (legal_empty hl)
  unfold Won at w
  rw [e] at w
  rw [← start_abs]
  refine .move _ _ (turn_white rfl) lm (fun x => ?_) w
  have := wi.2 x
  rw [nw] at this
  exact Bool.false_ne_true this

/-- The stronger theorem from a file rooted after White's first stone: the files need not prove the empty board
    itself, only the position after K10 with Black to move (every Black stone and the Black pass answered). -/
theorem pente_solved_any_pass_opened_lanes (fs : List ByteArray) (ks : List (Array Pos)) (out : Array Pos)
    (h : checkLanes fs ks = some out) (hs : opened ∈ out) : PenteIsAWinForWhiteAnyPass :=
  start_of_opened (joinLanes_sound fs ks #[] out (by simp) h opened hs)

end PenteCert
