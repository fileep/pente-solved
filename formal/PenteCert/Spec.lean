/-! # The rules of Pente used by the theorem

This file states the rules of Pente that the final theorem is about (the rule choices are recorded in
docs/lab/rules-signoff.md). It is written to be read by a person. Nothing here is used to run the checker; the checker
is proved correct against these definitions in the other files (Abs, Check, Sound, Sym, ...). So if the definitions
below say what you think Pente is, the theorem says what you think it says, and this is the only file you need to read
to judge that.

## How to read this file (for a Pente player who does not know Lean)

* `def Name ... : T := body` defines `Name`, a thing of type `T`; `abbrev` is the same, used for a short name.
  `(p : Pt)` after a name is an input called `p` of type `Pt`.
* `Prop` is the type of statements: things that are true or false. A `def` whose type is `Prop` defines a property or
  a claim, not a computation. For example `OnBoard p` is the statement "p is on the board".
* Blocks of text like this one are comments; the one just before a definition is its documentation. `--` starts a
  comment that runs to the end of the line. Comments do not affect the meaning.
* Logic: `∧` and, `∨` or, `¬` not, `→` implies (between types it also means "a function from ... to ..."),
  `∀ x, ...` for every x, `∃ x, ...` there is an x such that, `∃ d ∈ dirs, ...` there is a `d` in the list `dirs`
  such that.
* `A × B` is the type of pairs `(a, b)`; for a pair `p`, `p.1` is its first part and `p.2` its second.
* `Int` is the whole numbers, negative ones included; `Nat` is 0, 1, 2, ...
* `f x` is the function `f` applied to `x` (no brackets needed). For a game `g`, `g.stone q` is its `stone` field
  applied to the point `q`.
* `.white` is short for `Side.white` where Lean can tell that a `Side` is expected.
* `fun x => e` is the function that sends `x` to `e`; `fun _ => e` ignores its input.

## Where each rule of docs/lab/rules-signoff.md is

1. 19x19 board, White first, first stone on the centre K10 = (9, 9): `OnBoard`, `Game.start`, `Legal`.
2. A turn places one stone on an empty point: `Legal`, `Game.play`.
3. No tournament restriction on White's second stone: `Legal` has none.
4. Black may pass, White never passes: `Game.pass` and the case `WhiteWins.reply`; `WhiteWins` has no case in which
   White passes. Black's first turn: see the two statements at the end.
5. Captures of exactly two stones, several at once, safe to move into a bracket: `Captures`, `Game.play`.
6. Five or more in a row, or a fifth captured pair, wins at once: `WinningMove`.
7. Draws (full board, two passes in a row) are not written out: a draw is a game in which `WhiteWins` cannot be
   established, exactly like a Black win (see `WhiteWins`).
-/

-- Every name below lives in the namespace `Pente`, so its full name is e.g. `Pente.Game`.
namespace Pente

/-- A point: column and row, each from 0 to 18 on the board. The centre is (9, 9), which is K10 on a Pente board
    (the columns are lettered A to T without I, so K is the tenth column, number 9 when counting from 0).

    `Int × Int` is a pair of whole numbers. Points off the board are also values of this type, which keeps the
    arithmetic simple; `OnBoard` says which points are on the board. -/
abbrev Pt := Int × Int

/-- The two players. `inductive` lists every possible value, so a `Side` is `white` or `black` and nothing else.
    `deriving DecidableEq, Repr` asks Lean to generate the obvious code to test two sides for equality and to print a
    side; it adds nothing to the rules. -/
inductive Side where
  | white | black
deriving DecidableEq, Repr

/-- The opponent: `Side.other s`, also written `s.other`, is black when `s` is white and white when `s` is black.
    `Side → Side` says it takes a side and gives a side; the two lines starting with `|` are the two cases. -/
def Side.other : Side → Side
  | .white => .black
  | .black => .white

/-- `OnBoard p` is the statement "p is on the 19x19 board": the column `p.1` and the row `p.2` are both from 0 to 18.
    Every move must be on the board (see `Legal`), so in any game that starts from the empty board no point off the
    board ever holds a stone; lines of five and captures therefore simply stop at the edge. -/
def OnBoard (p : Pt) : Prop := 0 ≤ p.1 ∧ p.1 < 19 ∧ 0 ≤ p.2 ∧ p.2 < 19

/-- A position: the stones, the pairs each side has captured, and the side to move. `structure` defines a record
    with these named fields, and for a game `g` they are read as `g.stone`, `g.pairs` and `g.turn`.

    * `stone q` is what is on the point `q`. `Option Side` is "a side, or nothing": its values are `some .white`,
      `some .black` and `none` (empty). `Pt → Option Side` is a function from points to that, so the board is a
      map giving each point its contents.
    * `pairs s` is the number of pairs that side `s` has captured so far.
    * `turn` is the side to move.

    There is no move history. None is needed: the only rule that depends on history, that two passes in a row make a
    draw, never comes into play because White never passes (see `WhiteWins`). -/
structure Game where
  stone : Pt → Option Side
  pairs : Side → Nat
  turn : Side

/-- The eight directions, each written as a step (change of column, change of row): along the row both ways, along
    the column both ways, and along the two diagonals both ways. Each line through a point is covered twice, once in
    each direction. That is harmless for the test for five, and needed for captures, which can happen on either side
    of the new stone. `List Pt` is a list of points, and `[a, b, ...]` writes one out. -/
def dirs : List Pt := [(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1), (-1,1), (1,-1)]

/-- The point k steps from p in direction d: (column of p + k × column step of d, row of p + k × row step of d).
    `*` is multiplication. `k` may be negative, which walks the other way along the line, and `step p d 0` is `p`
    itself. For example `step (9, 9) (1, 1) 2` is `(11, 11)` and `step (9, 9) (1, 0) (-1)` is `(8, 9)`. -/
def step (p d : Pt) (k : Int) : Pt := (p.1 + k * d.1, p.2 + k * d.2)

/-- A stone of side s placed at p captures in direction d: exactly two enemy stones, then a stone of s.

    Walking from `p` in direction `d`, the first two points hold stones of the opponent (`s.other`) and the third holds
    a stone of `s`. This makes the pair exactly two stones: with three enemy stones in a row the third point holds an
    enemy stone, not one of `s`, so nothing is captured. The bracket must be closed by a stone of `s` already on the
    board; a point off the board holds no stone, so the edge of the board never closes a bracket.

    The test reads the position `g` from before the stone is placed. The point `p` itself is not one of the three
    points looked at, and `Game.play` only ever applies this test to the new stone of the side that moves. So only
    the mover captures, and a player who moves into a bracket (completing their own pair between two enemy stones)
    loses nothing. -/
def Captures (g : Game) (s : Side) (p d : Pt) : Prop :=
  g.stone (step p d 1) = some s.other ∧ g.stone (step p d 2) = some s.other ∧ g.stone (step p d 3) = some s

/-- Tells Lean that whether `Captures g s p d` holds can be worked out by computation (it is three equality tests),
    so that it can be used in `if ... then ... else` and counted with `countP` in `Game.play`. It adds no rule;
    `unfold Captures; infer_instance` is the proof that this is possible. -/
instance (g : Game) (s : Side) (p d : Pt) : Decidable (Captures g s p d) := by
  unfold Captures; infer_instance

/-- The side to move may play on any empty point, but the first stone must go on the centre.

    `Legal g p` is three conditions joined by "and" (`∧`):
    1. `p` is on the board;
    2. `p` is empty (`g.stone p = none`);
    3. if the whole board is empty (`∀ q, g.stone q = none`: every point `q` is empty), then `p` is the centre (9, 9).
       This is White's opening on the centre. The board is never empty again after the first move, because a move
       never removes the stone just placed, so this condition only constrains the very first stone.

    There is no other restriction: White's second stone may go anywhere (the tournament rule is not used; rule 3 of
    rules-signoff.md), and a point emptied by a capture may be played again. -/
def Legal (g : Game) (p : Pt) : Prop :=
  OnBoard p ∧ g.stone p = none ∧ ((∀ q, g.stone q = none) → p = (9, 9))

/-- The stone is placed, every captured pair is removed and counted, and the turn passes.

    `g.play p` is the position after the side to move (`g.turn`) puts a stone on `p`. It does not check that the move
    is legal; that is `Legal`'s job, and every use of `play` in `WhiteWins` comes with `Legal`. The new position is
    given field by field (`where` lists the fields of the new `Game`):

    * `stone q`: the point `q` holds the mover's stone if `q` is `p`. Otherwise it is emptied if it is one of the two
      stones of a captured pair, that is, if there is a direction `d` among the eight in which the new stone captures
      and `q` is 1 or 2 steps from `p` in that direction. Otherwise it is unchanged. All capturing directions are
      handled together, so one stone can capture several pairs at once.
    * `pairs s`: the mover's count goes up by the number of directions in which the new stone captures
      (`dirs.countP f` counts the entries of the list `dirs` for which `f` holds); the opponent's count is unchanged.
      Different directions always capture different pairs, so this is the number of pairs captured.
    * `turn`: the opponent is to move.

    Only enemy stones are ever removed, and only those bracketed by the new stone, so the mover never loses stones by
    their own move. -/
def Game.play (g : Game) (p : Pt) : Game where
  stone q :=
    if q = p then some g.turn
    else if ∃ d ∈ dirs, Captures g g.turn p d ∧ (q = step p d 1 ∨ q = step p d 2) then none
    else g.stone q
  pairs s := if s = g.turn then g.pairs s + dirs.countP (fun d => Captures g g.turn p d) else g.pairs s
  turn := g.turn.other

/-- The move p wins at once: the new stone is part of five or more in a row, or the mover now has five pairs.

    `WinningMove g p` holds when one of two things (`∨`, "or") is true:

    * Five in a row: there are a direction `d` and a whole number `k` from 0 to 4 such that, after the move, the five
      points `step p d (j - k)` for `j` = 0, 1, 2, 3, 4 all hold the mover's stones. As `j` runs from 0 to 4,
      `j - k` runs from `-k` to `4 - k`: five consecutive points on the line through `p` in direction `d`, and the
      point with `j = k` is `p` itself. So `k` says where the new stone sits in the five (with k = 0 it is at one end,
      with k = 4 at the other), and the five always includes the new stone. Six or more in a row through the new
      stone contains such a five, so an overline wins too.
      The test is made on the position after the move (`g.play p`), that is, after its captures; captures only remove
      enemy stones, so they cannot break the mover's line. The game ends here, so a five wins even if the opponent
      could have captured part of it.
    * Five pairs: after the move the mover (`g.turn`, the side that was to move in `g`) has captured five or more
      pairs in all.

    Only lines through the new stone are tested. That is enough, because any other five would have been made by an
    earlier move, which would already have ended the game. A move that both captures and completes five simply wins. -/
def WinningMove (g : Game) (p : Pt) : Prop :=
  (∃ d ∈ dirs, ∃ k : Int, 0 ≤ k ∧ k ≤ 4 ∧
    ∀ j : Int, 0 ≤ j → j ≤ 4 → (g.play p).stone (step p d (j - k)) = some g.turn) ∨
  5 ≤ (g.play p).pairs g.turn

/-- A pass changes only the side to move. `{ g with turn := g.turn.other }` means "the game `g` with its `turn` field
    replaced by the other side, and every other field (the stones and the pair counts) copied from `g`". -/
def Game.pass (g : Game) : Game := { g with turn := g.turn.other }

/-- White can force a win from g. Black may pass; a strategy for White never needs to.

    `inductive WhiteWins : Game → Prop` defines a property of positions by listing the only ways to establish it, the
    three cases `win`, `move` and `reply` below. Each case reads: if all the facts before the last `→` hold, then
    `WhiteWins g`. Because the definition is inductive, every proof of `WhiteWins g` is a finite tree built from these
    cases, that is, a complete winning strategy for White in which every line of play ends with a White win after
    finitely many moves. A position where no case applies is not a White win: a Black win, a full board, or a game
    White can only drag on forever.

    * `win`: White is to move and has a legal move that wins at once (`WinningMove`).
    * `move`: White is to move, plays a legal move `p` that does not win at once, and can force a win from the
      position after it. (Asking that `p` not win at once excludes nothing, since a winning move is covered by `win`.)
    * `reply`: Black is to move, and all of these hold:
      1. Black has no legal move that wins at once. Without this condition White could play on after Black had made
         five or taken a fifth pair; with it, a position where Black can win at once is never a White win.
      2. After every legal Black move, White can force a win.
      3. After a Black pass, White can force a win.

    White never passes. Allowing White to pass could only help White, so leaving it out makes the claim stronger;
    allowing Black to pass likewise only makes it stronger. On a full board Black has no legal move, so 1 and 2 hold
    trivially, but 3 then asks for a White win from a full board with White to move, where no case applies: a full
    board is never a White win, as a draw should not be.

    Notation: `(g : Game) (p : Pt)` names the position and the move used in a case, `g.turn = .white` means White is
    to move, and `∀ p, Legal g p → ...` means "for every legal move p, ...". -/
inductive WhiteWins : Game → Prop where
  -- White to move wins at once with the legal move p.
  | win (g : Game) (p : Pt) : g.turn = .white → Legal g p → WinningMove g p → WhiteWins g
  -- White to move plays the legal, not immediately winning move p, after which White can force a win.
  | move (g : Game) (p : Pt) : g.turn = .white → Legal g p → ¬ WinningMove g p → WhiteWins (g.play p) → WhiteWins g
  -- Black to move: Black cannot win at once, and every Black stone and the Black pass leave a White win.
  | reply (g : Game) : g.turn = .black →
      (∀ p, Legal g p → ¬ WinningMove g p) →
      (∀ p, Legal g p → WhiteWins (g.play p)) →
      WhiteWins g.pass → WhiteWins g

/-- The empty board, White to move. `fun _ => none` makes every point empty and `fun _ => 0` gives both sides no
    captured pairs; `{ field := value, ... }` builds a `Game` by giving each of its fields. -/
def Game.start : Game := { stone := fun _ => none, pairs := fun _ => 0, turn := .white }

/-- The theorem the project aims at: White opens in the centre, and whatever stone Black answers with, White can then
force a win, even if Black may pass at any later turn. It says nothing about Black passing on their first turn.

Read the formula as: for every point `p` (`∀ p`), if `p` is a legal move for Black after White's first stone on the
centre (`Game.start.play (9, 9)`), then White can force a win from the position after Black's stone on `p`. This
`def` only states the claim; the proof is `pente_solved` in Sound.lean, which derives it from a successful run of the
checker over the certificate files. -/
def PenteIsAWinForWhite : Prop :=
  ∀ p, Legal (Game.start.play (9, 9)) p → WhiteWins ((Game.start.play (9, 9)).play p)

/-- The stronger statement: Black may pass on every turn, the first one included.

It says White can force a win from the empty board. White's first stone is forced onto the centre by `Legal`, so this
implies `PenteIsAWinForWhite` and also covers a Black pass in reply to it. The proof is `pente_solved_any_pass` in
Sound.lean. -/
def PenteIsAWinForWhiteAnyPass : Prop := WhiteWins Game.start

end Pente
