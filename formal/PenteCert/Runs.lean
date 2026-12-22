import PenteCert.Lanes
/-! Joining separate runs of the checker.

    The certificates of the 54 classes of Black's first stones are checked class by class, each class in a run of its
    own (`checkLanes`). Every root a run returns is a won position, whatever the other runs did, so the runs need no
    order and share nothing: it is enough that the roots of all runs together cover Black's replies. -/
namespace PenteCert
open Pente

/-- One run: its files, the positions each file may assume, and the roots it returned. -/
abbrev Run := List ByteArray × List (Array Pos) × Array Pos

/-- Every root returned by a successful run is won. -/
theorem runs_won (rs : List Run) (h : ∀ r ∈ rs, checkLanes r.1 r.2.1 = some r.2.2) (out : Array Pos)
    (ho : ∀ a ∈ out, ∃ r ∈ rs, a ∈ r.2.2) : ∀ a ∈ out, Won a := by
  intro a ha
  obtain ⟨r, hr, m⟩ := ho a ha
  exact joinLanes_sound r.1 r.2.1 #[] r.2.2 (by simp) (h r hr) a m

/-- MAIN THEOREM, separate runs: if every run succeeded, and the positions `out`, each a root of one of the runs, cover
    Black's replies to the centre stone, White wins. The same conclusion as `pente_solved` and `pente_solved_lanes`. -/
theorem pente_solved_runs (rs : List Run) (h : ∀ r ∈ rs, checkLanes r.1 r.2.1 = some r.2.2) (out : Array Pos)
    (ho : ∀ a ∈ out, ∃ r ∈ rs, a ∈ r.2.2) (hc : coversAll out = true) : PenteIsAWinForWhite :=
  solved_of_won out (runs_won rs h out ho) hc

/-- The stronger theorem, separate runs: a last file `f`, rooted after White's first stone (`opened`, Black to move, the
    pass answered like every stone), may assume positions `k` that are roots of the earlier runs. The same conclusion as
    `pente_solved_any_pass_opened_lanes`. -/
theorem pente_solved_any_pass_opened_runs (rs : List Run) (h : ∀ r ∈ rs, checkLanes r.1 r.2.1 = some r.2.2)
    (known : Array Pos) (hk : ∀ a ∈ known, ∃ r ∈ rs, a ∈ r.2.2) (f : ByteArray) (k : Array Pos)
    (ha : k.toList.all (known.contains ·) = true) (ms : List Nat) (n : Nat)
    (hf : checkFile k f = some (ms, opened, n)) : PenteIsAWinForWhiteAnyPass := by
  have hw : ∀ a ∈ k, Won a := by
    intro a m
    have m' : a ∈ k.toList := by simpa using m
    exact runs_won rs h known hk a (Array.contains_iff_mem.1 (List.all_eq_true.1 ha a m'))
  exact start_of_opened (checkFile_sound k hw f ms opened n hf).1

end PenteCert
