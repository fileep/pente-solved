import PenteCert.Moves
import PenteCert.Sym
/-! The checker is correct: an accepted file proves that White can force a win from its root. -/
namespace PenteCert
open Pente V

/-- White can force a win from the checker position p. -/
def Won (p : Pos) : Prop := WhiteWins (abs p)

/-- A legal move of the specification is an empty cell. -/
theorem legal_cell {p : Pos} {q : Pt} (hq : Legal (abs p) q) : ∃ c, Empty p c ∧ pt c = q := by
  obtain ⟨c, hc, rfl⟩ := pt_surj q hq.1
  have n := (stone_none _).1 hq.2.1
  refine ⟨c, ⟨hc, ?_, ?_⟩, rfl⟩
  · rw [bit_pt]; cases e : p.w.test (idx (pt c))
    · rfl
    · exact absurd ⟨hq.1, e⟩ n.1
  · rw [bit_pt]; cases e : p.b.test (idx (pt c))
    · rfl
    · exact absurd ⟨hq.1, e⟩ n.2

theorem bit_lt (c : Nat) (h : c < 361) : bit c < 384 := by rw [bit_pt]; exact idx_lt _ (pt_on c h)

def emptyCells (p : Pos) : V := board.diff (p.w.or p.b)

theorem empty_iff (p : Pos) (c : Nat) (h : c < 361) : (emptyCells p).test (bit c) = true ↔ Empty p c := by
  unfold emptyCells Empty
  rw [test_diff _ _ _ (bit_lt c h), test_or]
  have := board_idx _ (pt_on c h)
  rw [← bit_pt] at this
  simp [this, h]

theorem turn_black {p : Pos} (h : p.turnW = false) : (abs p).turn = .black := by simp [abs, h]
theorem turn_white {p : Pos} (h : p.turnW = true) : (abs p).turn = .white := by simp [abs, h]

theorem and_zero {x y : V} (h : (x.and y).isZero = true) (i : UInt64) (hy : y.test i = true) : x.test i = false := by
  have := isZero_test _ h i
  rw [test_and, hy] at this; simpa using this

/-- No reply wins for Black. -/
theorem blackSafe_spec {p : Pos} (h : Valid p) (ht : p.turnW = false)
    (hs : blackSafe (emptyCells p) p (capCells p.b p.w) = true) (c : Nat) (hc : Empty p c) : ¬ WinningMove (abs p) (pt c) := by
  have w := winsAt_iff h c hc.1
  rw [turn_black ht] at w
  rw [← w]
  unfold blackSafe at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hs
  obtain ⟨⟨h5, hlt⟩, hcap⟩ := hs
  have he := (empty_iff p c hc.1).2 hc
  have nofive := and_zero h5 _ he
  unfold winsAt
  simp only [Bool.or_eq_true, own, cap, Side.other, nofive]
  rintro (x | x)
  · have x := of_decide_eq_true x
    have sp := (captures_spec h .black (pt c) (pt_on c hc.1)).1
    simp only [own, Side.other, ← bit_pt] at sp
    rcases hcap with z | z
    · have no := and_zero z _ he
      have nc := capCells_iff h .black (pt c) (pt_on c hc.1)
      simp only [own, Side.other, ← bit_pt, no] at nc
      have : dirs.countP (fun d => Captures (abs p) .black (pt c) d) = 0 := by
        rw [List.countP_eq_zero]
        intro d hd hh
        exact absurd (nc.2 ⟨d, hd, by simpa using hh⟩) (by simp)
      omega
    · have := List.all_eq_true.1 z c (List.mem_range.2 hc.1)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, test_and, he, Bool.and_true] at this
      rcases this with q | q
      · have nc := capCells_iff h .black (pt c) (pt_on c hc.1)
        simp only [own, Side.other, ← bit_pt, q] at nc
        have : dirs.countP (fun d => Captures (abs p) .black (pt c) d) = 0 := by
          rw [List.countP_eq_zero]
          intro d hd hh
          exact absurd (nc.2 ⟨d, hd, by simpa using hh⟩) (by simp)
        omega
      · omega
  · cases x

/-- If White would win at m after a pass, White still wins at m after a reply r elsewhere that captures nothing. -/
theorem default_spec (g : Game) (ht : g.turn = .black) (m r : Pt) (hm : Legal g.pass m) (hw : WinningMove g.pass m)
    (hr : g.stone r = none) (hne : r ≠ m) (hnc : ∀ d ∈ dirs, ¬ Captures g .black r d) : WhiteWins (g.play r) := by
  have tw : (g.play r).turn = .white := by simp [Game.play, ht, Side.other]
  have tp : g.pass.turn = .white := by simp [Game.pass, ht, Side.other]
  have st : ∀ q, q ≠ r → (g.play r).stone q = g.stone q := by
    intro q hq
    unfold Game.play; simp only [hq, ite_false, ht]
    rw [ite_eq_right]
    rintro ⟨d, hd, hc, _⟩; exact hnc d hd hc
  have keep : ∀ q s, g.stone q = some s → (g.play r).stone q = some s := by
    intro q s hq
    rw [st q (by rintro rfl; rw [hr] at hq; cases hq), hq]
  refine .win _ m tw ⟨hm.1, ?_, ?_⟩ ?_
  · rw [st m hne.symm]; exact hm.2.1
  · intro e; have := e r; simp [Game.play] at this
  · rw [winning_iff] at hw ⊢
    rw [tp] at hw; rw [tw]
    rcases hw with ⟨d, hd, k, a, b, h⟩ | h
    · exact .inl ⟨d, hd, k, a, b, fun j x y z => keep _ _ (h j x y z)⟩
    · right
      have mono : dirs.countP (fun d => Captures g.pass .white m d) ≤ dirs.countP (fun d => Captures (g.play r) .white m d) := by
        apply List.countP_mono_left
        intro d _ hc
        simp only [decide_eq_true_eq] at hc ⊢
        exact ⟨keep _ _ hc.1, keep _ _ hc.2.1, keep _ _ hc.2.2⟩
      have pr : (g.play r).pairs .white = g.pass.pairs .white := by simp [Game.play, Game.pass, ht]
      omega

/-- What the arguments of `slots` and `dflt` promise about the default. -/
def DfltOk (p : Pos) (d : Dflt) (bad : V) : Prop :=
  match d with
  | .win _ => ∀ c, Empty p c → bad.test (bit c) = false → Won (play p c)
  | .tmpl _ t => t ≠ 0
  | .none => True

theorem bit_toNat (c : Nat) (h : c < 361) : (bit c).toNat = c + c / 19 := by
  unfold bit; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega

/-- The run of cells c .. q-1 as a mask. -/
theorem run_mask (c q r : Nat) (h1 : c ≤ r) (h2 : r < q) (h3 : q ≤ 361) :
    ((below (bit (q-1) + 1)).diff (below (bit c))).test (bit r) = true := by
  have hr := bit_toNat r (by omega)
  have hc := bit_toNat c (by omega)
  have hq := bit_toNat (q-1) (by omega)
  have e : (bit (q-1) + 1).toNat = q - 1 + (q-1)/19 + 1 := by
    rw [UInt64.toNat_add, hq]; have : (1 : UInt64).toNat = 1 := by decide
    omega
  have n4 : (384 : UInt64).toNat = 384 := by decide
  have n5 : (385 : UInt64).toNat = 385 := by decide
  have l := bit_lt r (by omega)
  rw [test_diff _ _ _ l, test_below _ _ (by rw [UInt64.lt_iff_toNat_lt]; omega) l,
    test_below _ _ (by rw [UInt64.lt_iff_toNat_lt]; omega) l]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]
  omega

theorem black_node {p : Pos} (h : Valid p) (ht : p.turnW = false)
    (hs : blackSafe (emptyCells p) p (capCells p.b p.w) = true)
    (hr : ∀ r, Empty p r → Won (play p r)) (hp : Won (pass p)) : Won p := by
  refine .reply _ (turn_black ht) ?_ ?_ ?_
  · intro q hq
    obtain ⟨c, hc, rfl⟩ := legal_cell hq
    exact blackSafe_spec h ht hs c hc
  · intro q hq
    obtain ⟨c, hc, rfl⟩ := legal_cell hq
    rw [← play_abs h hc]; exact hr c hc
  · rw [← abs_pass]; exact hp

/-- The winning move waiting for White refutes the pass and every quiet reply elsewhere. -/
theorem default_ok {p : Pos} (h : Valid p) (ht : p.turnW = false) (m : Nat) (hl : legal p m = true)
    (hw : winsAt p.w p.b p.capW (bit m) = true) :
    DfltOk p (.win m) ((capCells p.b p.w).or (one (bit m))) ∧ Won (pass p) := by
  obtain ⟨hm, lm⟩ := legal_iff h m hl
  have tp : (abs (pass p)).turn = .white := turn_white (by simp [pass, ht])
  have w := winsAt_iff (valid_pass h) m hm
  rw [tp] at w
  have w := w.1 hw
  have lp : Legal (abs p).pass (pt m) := lm
  constructor
  · intro c hc hb
    rw [test_or, test_one _ _ (bit_lt m hm), Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
    unfold Won
    rw [play_abs h hc]
    rw [abs_pass] at w
    refine default_spec _ (turn_black ht) (pt m) (pt c) lp w (empty_none hc) ?_ ?_
    · intro e; exact hb.2 (by rw [bit_pt, bit_pt, e])
    · intro d hd hcap
      have := (capCells_iff h .black (pt c) (pt_on c hc.1)).2 ⟨d, hd, hcap⟩
      rw [← bit_pt] at this
      simp only [own, Side.other, hb.1] at this; cases this
  · exact .win _ (pt m) tp (by rw [abs_pass]; exact lp) w

theorem symCell_fin : ∀ s : Fin 8, ∀ c : Fin 361, symCell s.val c.val < 361 ∧ pt (symCell s.val c.val) = sym s.val (pt c.val) := by
  decide +kernel

/-- A position equal to a won one under a symmetry is won. -/
theorem same_won {s : Nat} {p a : Pos} (h : sameUnder s p a = true) (w : Won a) : Won p := by
  unfold sameUnder at h
  split at h
  · rw [← of_decide_eq_true h]; exact w
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, ht⟩, h1⟩, h2⟩, hc⟩ := h
    have e : abs p = (abs a).map (sym s) := by
      have st : ∀ (S T : V), (∀ c, c < 361 → S.test (bit c) = T.test (bit (symCell s c))) → ∀ q, holds S q ↔ holds T (sym s q) := by
        intro S T hST q
        unfold holds
        rw [sym_board]
        by_cases o : OnBoard q
        · obtain ⟨c, hc, rfl⟩ := pt_surj q o
          have k := (symCell_fin ⟨s, hs⟩ ⟨c, hc⟩).2
          simp only at k
          rw [← bit_pt, hST c hc, bit_pt, k]
        · simp [o]
      have hw := st p.w a.w (fun c hc' => by
        have := List.all_eq_true.1 hc c (List.mem_range.2 hc')
        simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1)
      have hb := st p.b a.b (fun c hc' => by
        have := List.all_eq_true.1 hc c (List.mem_range.2 hc')
        simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.2)
      unfold abs Game.map
      simp only [hw, hb, ht]
      congr 1
      funext x; cases x <;> simp [cap, h1, h2]
    unfold Won
    rw [e]; exact wins_sym s w

/-- The four checking functions are correct, for any step budget. -/
theorem sound (an : Array Pos) (f : ByteArray) (ha : ∀ a ∈ an, Won a) : ∀ n,
    (∀ o p, Valid p → item an f n o p ≠ 0 → Won p) ∧
    (∀ o p d, Valid p → node an f n o p d ≠ 0 → Won p) ∧
    (∀ o p d bad c, Valid p → DfltOk p d bad → slots an f n o p d (emptyCells p) bad c ≠ 0 →
        ∀ r, c ≤ r → Empty p r → Won (play p r)) ∧
    (∀ p d bad c q, Valid p → DfltOk p d bad → dflt an f n p d (emptyCells p) bad c q = true →
        q ≤ 361 → ∀ r, c ≤ r → r < q → Empty p r → Won (play p r)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o p _ h; simp [item] at h
    · intro o p d _ h; simp [node] at h
    · intro o p d bad c _ _ h; simp [slots] at h
    · intro p d bad c q _ _ h; simp [dflt] at h
  | succ n ih =>
    obtain ⟨iitem, inode, islots, idflt⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o p hv h
      unfold item at h
      simp only at h
      split at h
      · split at h
        · rename_i hh
          rw [Bool.and_eq_true] at hh
          obtain ⟨hm, lm⟩ := legal_iff hv _ hh.2
          have w := winsAt_iff hv _ hm
          rw [turn_white hh.1] at w
          split at h
          · rename_i hw
            exact .win _ _ (turn_white hh.1) lm (w.1 hw)
          · rename_i hw
            split at h
            · exact absurd rfl h
            · refine .move _ _ (turn_white hh.1) lm (fun x => hw (w.2 x)) ?_
              have he := legal_empty hh.2
              rw [← play_abs hv he]
              exact iitem _ _ (play_valid hv he) h
        · exact absurd rfl h
      · split at h
        · exact inode _ _ _ hv h
        · split at h
          · exact inode _ _ _ hv h
          · split at h
            · exact inode _ _ _ hv h
            · split at h
              · split at h
                · rename_i a hh
                  split at h
                  · rename_i hu; exact same_won hu (ha _ (Array.mem_of_getElem? hh))
                  · exact absurd rfl h
                · exact absurd rfl h
              · exact absurd rfl h
    · intro o p d hv h
      unfold node at h
      simp only at h
      split at h
      · exact absurd rfl h
      · rename_i hs
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true, Bool.not_eq_false] at hs
        obtain ⟨ht, hs⟩ := hs
        split at h
        · split at h
          · rename_i hh
            rw [Bool.and_eq_true] at hh
            have k := default_ok hv ht _ hh.1 hh.2
            exact black_node hv ht hs (fun r hr => islots _ _ _ _ _ hv k.1 h r (Nat.zero_le _) hr) k.2
          · exact absurd rfl h
        · split at h
          · rename_i hh
            refine black_node hv ht hs (fun r hr => islots _ _ _ _ _ hv (show DfltOk p (.tmpl _ _) zero from hh.2) h r (Nat.zero_le _) hr) ?_
            exact iitem _ _ (valid_pass hv) (by rw [hh.1]; exact hh.2)
          · exact absurd rfl h
        · split at h
          · exact absurd rfl h
          · rename_i hh
            exact black_node hv ht hs (fun r hr => islots _ _ _ _ _ hv (show DfltOk p .none zero from trivial) hh r (Nat.zero_le _) hr)
              (iitem _ _ (valid_pass hv) h)
    · intro o p d bad c hv hd h r hcr hr
      unfold slots at h
      split at h
      · exact absurd hr.1 (by omega)
      · split at h
        · rename_i hc he
          refine islots _ _ _ _ _ hv hd h r ?_ hr
          rcases Nat.lt_or_eq_of_le hcr with x | rfl
          · exact x
          · have := (empty_iff p c (by omega)).2 hr
            rw [this] at he; simp at he
        · simp only at h
          split at h
          · split at h
            · rename_i hh
              rcases Nat.lt_or_ge r (c+1) with x | x
              · exact idflt _ _ _ _ _ hv hd hh (by omega) r hcr x hr
              · exact islots _ _ _ _ _ hv hd h r x hr
            · exact absurd rfl h
          · split at h
            · split at h
              · rename_i hq
                split at h
                · rename_i hh
                  rcases Nat.lt_or_ge r (u16 f (o+1)) with x | x
                  · exact idflt _ _ _ _ _ hv hd hh hq.2 r hcr x hr
                  · exact islots _ _ _ _ _ hv hd h r x hr
                · exact absurd rfl h
              · exact absurd rfl h
            · split at h
              · split at h
                · rename_i hh
                  exact idflt _ _ _ _ _ hv hd hh (by omega) r hcr hr.1 hr
                · exact absurd rfl h
              · split at h
                · exact absurd rfl h
                · rename_i hc he _ _ _ hh
                  rcases Nat.lt_or_eq_of_le hcr with x | rfl
                  · exact islots _ _ _ _ _ hv hd h r x hr
                  · exact iitem _ _ (play_valid hv hr) hh
    · intro p d bad c q hv hd h hq r hcr hrq hr
      unfold dflt at h
      split at h
      · cases h
      · apply hd r hr
        have := and_zero h (bit r) (run_mask c q r hcr hrq hq)
        rw [test_and, (empty_iff p r hr.1).2 hr, Bool.and_true] at this
        exact this
      · split at h
        · omega
        · split at h
          · rename_i hc he
            refine idflt _ _ _ _ _ hv hd h hq r ?_ hrq hr
            rcases Nat.lt_or_eq_of_le hcr with x | rfl
            · exact x
            · have := (empty_iff p c hr.1).2 hr
              rw [this] at he; simp at he
          · split at h
            · rename_i hh
              rcases Nat.lt_or_eq_of_le hcr with x | rfl
              · exact idflt _ _ _ _ _ hv hd h hq r x hrq hr
              · exact iitem _ _ (play_valid hv hr) (by rw [hh]; exact hd)
            · cases h

theorem readPos_valid {f : ByteArray} {o o3 : Nat} {p : Pos} (h : readPos f o = some (p, o3)) : Valid p := by
  unfold readPos at h
  simp only at h
  split at h
  · rename_i hh
    obtain ⟨_, _, _, hsub, hdis⟩ := hh
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    generalize readStones f (o+5) (u16 f (o+3)) = w at hsub hdis ⊢
    generalize readStones f (o + 5 + 2 * u16 f (o+3) + 2) (u16 f (o + 5 + 2 * u16 f (o+3))) = b at hsub hdis ⊢
    have s : ∀ i, w.test i = true ∨ b.test i = true → board.test i = true := by
      intro i hi
      have l : i < 384 := by rcases hi with hi | hi <;> exact test_lt _ _ hi
      have := isZero_test _ hsub i
      rw [test_diff _ _ _ l, test_or] at this
      rcases hi with hi | hi <;> simpa [hi] using this
    refine ⟨fun i hi => s i (.inl hi), fun i hi => s i (.inr hi), ?_⟩
    rintro i ⟨x, y⟩
    have := isZero_test _ hdis i
    rw [test_and] at this; simp only at x y; rw [x, y] at this; cases this
  · cases h

/-- Reading records keeps every anchor won; an accepted file's root is the last one. -/
theorem records_sound (f : ByteArray) (known : Array Pos) (hk : ∀ a ∈ known, Won a) (root : Pos) :
    ∀ n o an last k, (∀ a ∈ an, Won a) → (last = true → Won root) →
    records f known root n o an last = some k → Won root := by
  intro n
  induction n with
  | zero => intro o an last k _ _ h; simp [records] at h
  | succ n ih =>
    intro o an last k ha hl h
    have push : ∀ p, Won p → ∀ a ∈ an.push p, Won a := by
      intro p hp a hm
      rcases Array.mem_push.1 hm with x | rfl
      · exact ha a x
      · exact hp
    unfold records at h
    simp only at h
    split at h
    · split at h
      · cases h
      · rename_i p o3 hp
        split at h
        · rename_i hi
          have won := (sound an f ha fuel).1 _ _ (readPos_valid hp) (by rw [hi]; omega)
          refine ih _ _ _ _ (push p won) ?_ h
          intro e; rw [← of_decide_eq_true e]; exact won
        · cases h
    · split at h
      · split at h
        · cases h
        · rename_i p o3 hp
          split at h
          · rename_i hc
            exact ih _ _ _ _ (push p (hk p (Array.contains_iff_mem.1 hc))) (by simp) h
          · cases h
      · split at h
        · exact ih _ _ _ _ ha hl h
        · split at h
          · split at h
            · rename_i hh; exact hl hh.1
            · cases h
          · cases h

/-- The game after a list of moves (raw cells) from g. -/
def after : List Nat → Game → Game
  | [], g => g
  | m :: ms, g => after ms (g.play (pt m))

theorem playRoot_spec : ∀ ms p q, Valid p → playRoot ms p = some q → Valid q ∧ abs q = after ms (abs p)
  | [], p, q, hv, h => by simp [playRoot] at h; subst h; exact ⟨hv, rfl⟩
  | m :: ms, p, q, hv, h => by
    unfold playRoot at h
    simp only at h
    generalize (if p.turnW = true then !winsAt p.w p.b p.capW (bit m) else !winsAt p.b p.w p.capB (bit m)) = ok at h
    split at h
    · rename_i hh
      rw [Bool.and_eq_true] at hh
      have e := legal_empty hh.1
      have r := playRoot_spec ms _ q (play_valid hv e) h
      rw [play_abs hv e] at r
      exact r
    · cases h

theorem start_valid : Valid startPos := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> simp [startPos, test_zero]

theorem start_abs : abs startPos = Game.start := by
  have : ∀ q, ¬ holds zero q := by intro q h; have := h.2; rw [test_zero] at this; cases this
  unfold abs startPos Game.start
  simp only [this, ite_false, ite_true]
  congr; funext s; cases s <;> rfl

/-- One file: if the positions in `known` are won and the file is accepted, its root is won. -/
theorem checkFile_sound (known : Array Pos) (hk : ∀ a ∈ known, Won a) (f : ByteArray) (ms : List Nat) (root : Pos) (k : Nat)
    (h : checkFile known f = some (ms, root, k)) : Won root ∧ WhiteWins (after ms Game.start) := by
  unfold checkFile at h
  simp only at h
  split at h
  · split at h
    · cases h
    · rename_i r hr
      obtain ⟨_, e⟩ := playRoot_spec _ _ _ start_valid hr
      rw [start_abs] at e
      rw [Option.map_eq_some_iff] at h
      obtain ⟨k', hk', hh⟩ := h
      have w := records_sound f known hk r _ _ _ _ _ (by simp) (by simp) hk'
      simp only [Prod.mk.injEq] at hh
      refine ⟨hh.2.1 ▸ w, ?_⟩
      unfold Won at w
      rw [e] at w
      rw [← hh.1]; exact w
  · cases h

theorem checkAll_sound : ∀ (fs : List ByteArray) (known out : Array Pos), (∀ a ∈ known, Won a) →
    checkAll fs known = some out → ∀ a ∈ out, Won a
  | [], known, out, hk, h => by simp [checkAll] at h; subst h; exact hk
  | f :: fs, known, out, hk, h => by
    unfold checkAll at h
    split at h
    · cases h
    · rename_i ms root k hf
      refine checkAll_sound fs _ out ?_ h
      intro a hm
      rcases Array.mem_push.1 hm with x | rfl
      · exact hk a x
      · exact (checkFile_sound known hk f ms _ k hf).1

theorem opened_spec : Valid opened ∧ abs opened = Game.start.play (9, 9) := by
  have h : playRoot [180] startPos = some opened := by decide +kernel
  have := playRoot_spec _ _ _ start_valid h
  rw [start_abs] at this; exact this

/-- If every position in `out` is won and, up to symmetry, they cover every first stone of Black after K10, then
    Pente is a win for White. -/
theorem solved_of_won (out : Array Pos) (won : ∀ a ∈ out, Won a) (hc : coversAll out = true) :
    PenteIsAWinForWhite := by
  obtain ⟨v, e⟩ := opened_spec
  intro p hp
  rw [← e] at hp ⊢
  obtain ⟨c, hc1, rfl⟩ := pt_surj p hp.1
  have k := List.all_eq_true.1 hc c (List.mem_range.2 hc1)
  simp only [Bool.or_eq_true, beq_iff_eq] at k
  have em : Empty opened c := by
    have n := (stone_none _).1 hp.2.1
    have o := pt_on c hc1
    unfold Empty
    rw [bit_pt]
    exact ⟨hc1, Bool.eq_false_iff.2 fun x => n.1 ⟨o, x⟩, Bool.eq_false_iff.2 fun x => n.2 ⟨o, x⟩⟩
  rcases k with rfl | k
  · exact absurd hp.2.1 (by rw [e]; decide)
  · obtain ⟨i, hi, k⟩ := Array.any_eq_true.1 k
    obtain ⟨s, _, hs⟩ := List.any_eq_true.1 k
    have w := same_won hs (won _ (Array.getElem_mem hi))
    unfold Won at w
    rw [play_abs v em] at w; exact w

/-- MAIN THEOREM. If the checker accepts a list of files, and the positions they prove cover every first stone of Black
    after K10, then White can force a win at Pente (Black may pass on any turn but the first). -/
theorem pente_solved (fs : List ByteArray) (out : Array Pos) (h : checkAll fs #[] = some out)
    (hc : coversAll out = true) : PenteIsAWinForWhite :=
  solved_of_won out (checkAll_sound fs #[] out (by simp) h) hc

/-- The stronger theorem: if the files also prove the empty board itself, Black may pass on the first turn too. -/
theorem pente_solved_any_pass (fs : List ByteArray) (out : Array Pos) (h : checkAll fs #[] = some out)
    (hs : startPos ∈ out) : PenteIsAWinForWhiteAnyPass := by
  have := checkAll_sound fs #[] out (by simp) h startPos hs
  unfold Won at this
  rw [start_abs] at this; exact this

end PenteCert
