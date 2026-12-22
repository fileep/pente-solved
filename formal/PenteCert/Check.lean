import PenteCert.Bits
/-! The certificate checker (docs/lab/cert-format.md, rules 2) on sets of points. Point (x, y) is bit 20*y + x, so
    column 19 is always empty and no line wraps round an edge. Cells in the file are 19*y + x.
    Every function that loops takes a step budget `n`; running out is a rejection. -/
namespace PenteCert
open V

structure Pos where
  w : V            -- Player 1's stones (White)
  b : V            -- Player 2's stones (Black)
  capW : Nat       -- pairs captured by White
  capB : Nat
  turnW : Bool     -- White to move
deriving DecidableEq, Inhabited

@[inline] def bit (c : Nat) : UInt64 := (c + c / 19).toUInt64
def board : V := ⟨0xf7ffff7ffff7ffff, 0xff7ffff7ffff7fff, 0xfff7ffff7ffff7ff, 0xffff7ffff7ffff7f, 0x7ffff7ffff7ffff7, 0x7ffff7ffff7ffff⟩

/-- Cells whose next 1, 2, 3, 4 cells along `f` are all in s. -/
@[always_inline, inline] def fivesAxis (f g : V → V) (s acc : V) : V :=
  let a1 := f s; let a2 := f (s.and a1); let a3 := f (s.and a2); let a4 := f (s.and a3)
  let b1 := g s; let b2 := g (s.and b1); let b3 := g (s.and b2); let b4 := g (s.and b3)
  acc.or (a4.or ((a3.and b1).or ((a2.and b2).or ((a1.and b3).or b4))))

/-- Cells (empty or not) where a stone completes five or more of s. -/
@[noinline] def fives (s : V) : V :=
  fivesAxis (·.dn 19) (·.up 19) s (fivesAxis (·.dn 21) (·.up 21) s
    (fivesAxis (·.dn 20) (·.up 20) s (fivesAxis (·.dn 1) (·.up 1) s zero)))

/-- Cells whose next three cells along `f` are opp, opp, own. -/
@[always_inline, inline] def tri (f : V → V) (own opp : V) : V := f (opp.and (f (opp.and (f own))))

/-- Cells where a stone of `own` captures. -/
@[noinline] def capCells (own opp : V) : V :=
  (tri (·.dn 1) own opp).or ((tri (·.up 1) own opp).or ((tri (·.dn 20) own opp).or ((tri (·.up 20) own opp).or
  ((tri (·.dn 21) own opp).or ((tri (·.up 21) own opp).or ((tri (·.dn 19) own opp).or (tri (·.up 19) own opp)))))))

@[always_inline, inline] def capDir (f : V → V) (off : UInt64) (own opp : V) (i : UInt64) (acc : V × Nat) : V × Nat :=
  if (tri f own opp).test i then ((acc.1.or (one (i + off))).or (one (i + off + off)), acc.2 + 1) else acc

/-- The stones removed and the pairs scored by a stone of `own` at bit i. -/
@[noinline] def captures (own opp : V) (i : UInt64) : V × Nat :=
  capDir (·.dn 1) 1 own opp i <| capDir (·.up 1) (-1) own opp i <| capDir (·.dn 20) 20 own opp i <|
  capDir (·.up 20) (-20) own opp i <| capDir (·.dn 21) 21 own opp i <| capDir (·.up 21) (-21) own opp i <|
  capDir (·.dn 19) 19 own opp i <| capDir (·.up 19) (-19) own opp i (zero, 0)

def winsAt (own opp : V) (cap : Nat) (i : UInt64) : Bool :=
  decide (5 ≤ cap + (captures own opp i).2) || (fives own).test i

def legal (p : Pos) (c : Nat) : Bool :=
  decide (c < 361) && !(p.w.or p.b).test (bit c) && (c == 180 || !(p.w.or p.b).isZero)

def play (p : Pos) (c : Nat) : Pos :=
  let i := bit c
  if p.turnW then
    let r := captures p.w p.b i
    { w := p.w.or (one i), b := p.b.diff r.1, capW := p.capW + r.2, capB := p.capB, turnW := false }
  else
    let r := captures p.b p.w i
    { w := p.w.diff r.1, b := p.b.or (one i), capW := p.capW, capB := p.capB + r.2, turnW := true }

def pass (p : Pos) : Pos := { p with turnW := !p.turnW }

/-- No empty cell wins at once for Black. `cc`: the cells where Black captures. -/
def blackSafe (e : V) (p : Pos) (cc : V) : Bool :=
  ((fives p.b).and e).isZero && decide (p.capB < 5) &&
  ((cc.and e).isZero || (List.range 361).all fun c =>
    !(cc.and e).test (bit c) || decide (p.capB + (captures p.b p.w (bit c)).2 < 5))

@[inline] def u8 (f : ByteArray) (o : Nat) : Nat := if h : o < f.size then f[o].toNat else 255
@[inline] def u16 (f : ByteArray) (o : Nat) : Nat := u8 f o + 256 * u8 f (o+1)
@[inline] def u32 (f : ByteArray) (o : Nat) : Nat := u16 f o + 65536 * u16 f (o+2)

/-- What refutes the replies not listed one by one: nothing, a winning move of White's, or a shared item. -/
inductive Dflt where
  | none
  | win (m : Nat)
  | tmpl (start stop : Nat)

/-- Where symmetry s (mirror if s ≥ 4, then s mod 4 quarter turns) sends raw cell c. -/
def symCell (s c : Nat) : Nat :=
  let x := c % 19; let y := c / 19
  let x := if 4 ≤ s then 18 - x else x
  match s % 4 with
  | 0 => 19 * y + x
  | 1 => 19 * x + (18 - y)
  | 2 => 19 * (18 - y) + (18 - x)
  | _ => 19 * (18 - x) + y

/-- p is the position a seen through symmetry s: every cell c of p equals cell `symCell s c` of a. -/
def sameUnder (s : Nat) (p a : Pos) : Bool :=
  if s = 0 then decide (a = p) else
  decide (s < 8) && p.turnW == a.turnW && p.capW == a.capW && p.capB == a.capB &&
  (List.range 361).all fun c =>
    p.w.test (bit c) == a.w.test (bit (symCell s c)) && p.b.test (bit c) == a.b.test (bit (symCell s c))

mutual
/-- Checks one item at `o` for position p; the offset after it, or 0 for a rejection. -/
def item (an : Array Pos) (f : ByteArray) : Nat → Nat → Pos → Nat
  | 0, _, _ => 0
  | n+1, o, p =>
    let t := u8 f o
    if 0x80 ≤ t ∧ t ≤ 0x83 then
      let m := (t % 2) * 256 + u8 f (o+1)
      if p.turnW && legal p m then
        if winsAt p.w p.b p.capW (bit m) then (if 0x82 ≤ t then o+2 else 0)
        else if 0x82 ≤ t then 0 else item an f n (o+2) (play p m)
      else 0
    else if t = 2 then node an f n (o+3) p (.win (u16 f (o+1)))
    else if t = 7 then node an f n (o + 5 + u32 f (o+1)) p (.tmpl (o+5) (o + 5 + u32 f (o+1)))
    else if t = 1 then node an f n (o+1) p .none
    else if t = 3 then
      match an[u32 f (o+2)]? with
      | some a => if sameUnder (u8 f (o+1)) p a then o+6 else 0
      | none => 0
    else 0

/-- Black to move: no reply wins, and every reply (and the pass) is refuted. -/
def node (an : Array Pos) (f : ByteArray) : Nat → Nat → Pos → Dflt → Nat
  | 0, _, _, _ => 0
  | n+1, o, p, d =>
    let e := board.diff (p.w.or p.b)
    let cc := capCells p.b p.w
    if p.turnW || !blackSafe e p cc then 0 else
    match d with
    | .win m =>
      if legal p m && winsAt p.w p.b p.capW (bit m) then slots an f n o p d e (cc.or (one (bit m))) 0 else 0
    | .tmpl s t =>
      if item an f n s (pass p) = t ∧ t ≠ 0 then slots an f n o p d e zero 0 else 0
    | .none =>
      let o := slots an f n o p d e zero 0
      if o = 0 then 0 else item an f n o (pass p)

/-- The replies at cells c and up: one slot per empty cell, or a run that takes the default. -/
def slots (an : Array Pos) (f : ByteArray) : Nat → Nat → Pos → Dflt → V → V → Nat → Nat
  | 0, _, _, _, _, _, _ => 0
  | n+1, o, p, d, e, bad, c =>
    if 361 ≤ c then o
    else if !e.test (bit c) then slots an f n o p d e bad (c+1)
    else
      let t := u8 f o
      if t = 4 then (if dflt an f n p d e bad c (c+1) then slots an f n (o+1) p d e bad (c+1) else 0)
      else if t = 5 then
        let q := u16 f (o+1)
        if c < q ∧ q ≤ 361 then (if dflt an f n p d e bad c q then slots an f n (o+3) p d e bad q else 0) else 0
      else if t = 8 then (if dflt an f n p d e bad c 361 then o+1 else 0)
      else
        let o := item an f n o (play p c)
        if o = 0 then 0 else slots an f n o p d e bad (c+1)

/-- The default refutes the replies at all empty cells from c up to q (not included). -/
def dflt (an : Array Pos) (f : ByteArray) : Nat → Pos → Dflt → V → V → Nat → Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | n+1, p, d, e, bad, c, q =>
    match d with
    | .none => false
    | .win _ => ((bad.and e).and ((below (bit (q-1) + 1)).diff (below (bit c)))).isZero
    | .tmpl s t =>
      if q ≤ c then true
      else if !e.test (bit c) then dflt an f n p d e bad (c+1) q
      else if item an f n s (play p c) = t then dflt an f n p d e bad (c+1) q else false
end

def readStones (f : ByteArray) (o n : Nat) : V :=
  (List.range n).foldl (fun a i => a.or (one (bit (u16 f (o + 2*i))))) zero

def startPos : Pos := { w := zero, b := zero, capW := 0, capB := 0, turnW := true }

/-- The position after the moves, if each is legal and none wins. -/
def playRoot : List Nat → Pos → Option Pos
  | [], p => some p
  | m :: ms, p =>
    let ok := if p.turnW then !winsAt p.w p.b p.capW (bit m) else !winsAt p.b p.w p.capB (bit m)
    if legal p m && ok then playRoot ms (play p m) else none

def fuel : Nat := 2^62

/-- A stored position at o: side to move, pairs, White's cells, Black's cells. The offset after it, if it is sound. -/
def readPos (f : ByteArray) (o : Nat) : Option (Pos × Nat) :=
  let n1 := u16 f (o+3); let o2 := o + 5 + 2*n1
  let n2 := u16 f o2
  let w := readStones f (o+5) n1
  let b := readStones f (o2+2) n2
  if (u8 f o = 1 ∨ u8 f o = 2) ∧ u8 f (o+1) < 5 ∧ u8 f (o+2) < 5 ∧ ((w.or b).diff board).isZero ∧ (w.and b).isZero then
    some ({ w := w, b := b, capW := u8 f (o+1), capB := u8 f (o+2), turnW := u8 f o == 1 }, o2 + 2 + 2*n2)
  else none

/-- Reads records: segments (a position and an item proving it), assumptions (a position some earlier file proved:
    it must be in `known`), notes, the end. Every accepted position becomes an anchor. The last one must be the root. -/
def records (f : ByteArray) (known : Array Pos) (root : Pos) : Nat → Nat → Array Pos → Bool → Option Nat
  | 0, _, _, _ => none
  | n+1, o, an, last =>
    let t := u8 f o
    if t = 0x53 then
      match readPos f (o+1) with
      | none => none
      | some (p, o3) =>
        if item an f fuel (o3+4) p = o3 + 4 + u32 f o3 then
          records f known root n (o3 + 4 + u32 f o3) (an.push p) (decide (p = root))
        else none
    else if t = 0x41 then
      match readPos f (o+1) with
      | none => none
      | some (p, o3) => if known.contains p then records f known root n o3 (an.push p) false else none
    else if t = 0x4D then records f known root n (o + 5 + u32 f (o+1)) an last
    else if t = 0x45 then
      (if last ∧ u32 f (o+1) = an.size ∧ u32 f (o+5) = 0 ∧ o + 9 = f.size then some an.size else none)
    else none

/-- Checks one file, given positions already proved: its root moves, root position and number of anchors. -/
def checkFile (known : Array Pos) (f : ByteArray) : Option (List Nat × Pos × Nat) :=
  if u32 f 0 = 0x544E4550 ∧ u32 f 4 = 0x54524543 ∧ u16 f 8 = 1 ∧ u16 f 10 = 2 ∧ u16 f 12 = 1 then
    let ms := (List.range (u16 f 14)).map fun i => u16 f (16 + 2*i)
    match playRoot ms startPos with
    | none => none
    | some root => (records f known root fuel (16 + 2 * u16 f 14) #[] false).map fun k => (ms, root, k)
  else none

/-- Checks files in order; each may use the roots of the ones before it. -/
def checkAll : List ByteArray → Array Pos → Option (Array Pos)
  | [], known => some known
  | f :: fs, known =>
    match checkFile known f with
    | none => none
    | some (_, root, _) => checkAll fs (known.push root)

/-- K10 is cell 180. -/
def opened : Pos := play startPos 180

/-- Every first stone of Black gives a position in `known`, up to symmetry. -/
def coversAll (known : Array Pos) : Bool :=
  (List.range 361).all fun c => c == 180 || known.any fun a => (List.range 8).any fun s => sameUnder s (play opened c) a

end PenteCert
