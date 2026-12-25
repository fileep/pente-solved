# How the proof works

This page explains the proof from the claim down to the files, for readers who know Pente but not Lean. File names
link to the sources. For the files themselves, see [files.md](files.md).

## 1. The claim

[formal/PenteCert/Spec.lean](../formal/PenteCert/Spec.lean) defines the game: points, stones, captured pairs, legal
moves, captures, winning moves and passes. It ends with two statements:

- `PenteIsAWinForWhite`: after White's first stone on K10, whatever stone Black places, White can force a win.
  Black may pass on every later turn.
- `PenteIsAWinForWhiteAnyPass`: the same, and Black may also pass on the very first turn.
  This is `WhiteWins Game.start`: White wins from the empty board.

`WhiteWins g` ("White can force a win from position `g`") is defined by three cases:

- **win**: White is to move and has a legal move that wins at once.
- **move**: White is to move and plays a legal move after which White can force a win.
- **reply**: Black is to move, Black has no move that wins at once, and White can force a win after *every* legal
  Black stone *and* after a Black pass.

A proof of `WhiteWins g` is built from finitely many of these cases. So it is a complete strategy for White in
which every line of play ends in a White win. A full board, or a game that goes on forever, is never a White win.
White never passes, which only makes the claim harder to prove.

[formal/rules-review/Referee.lean](../formal/rules-review/Referee.lean) proves that this reading is right. From a
proof of `WhiteWins`, it builds one strategy for White and one bound on the number of turns. It then shows that
this strategy beats every legal play of Black within that bound. The games are played out in a separate model of
the game with a referee that declares the result: a win, a draw on a full board, or a draw after two passes in a
row.

## 2. Symmetry: 360 replies, 54 cases

After K10, Black has 360 places for a stone. The board has 8 symmetries that keep K10 fixed (4 rotations, each
with or without a mirror), and they group the 360 points into 54 classes. Each class has exactly one point in the
triangle K10–T10–T19 (column K to T, row 10 to 19, on or below the diagonal from K10 to T19), and the classes
are named by that point: L10, L11, M10, …, T19. Only those 54 positions need a proof. The checker compares
positions under all 8 symmetries.

The covering is tested in two ways, one for each theorem:

- For `pente_solved_lanes`: `coversAll` in [Check.lean](../formal/PenteCert/Check.lean). For every point other
  than K10, the position "K10, then Black on that point" must equal, under one of the 8 symmetries, the root of a
  file that was accepted.
- For `pente_solved_any_pass_opened_lanes`, the stronger theorem: here no separate test is needed. The file
  `kpass/k10.pcrt` has as its root the position after K10, Black to move. Its Black node answers all 360 stones,
  each through a symmetry from one of the 54 assumed reply positions, and it also answers the pass. The checker
  checks this like any other file.

## 3. Certificates

A certificate file stores White's strategy from one position, the file's **root**. The root is written in the file
as the list of moves that leads to it from the empty board.

Inside the file, the strategy is a tree:

- At **White's** turns it stores one move: either a move that wins at once, or a move followed by the strategy
  after it.
- At **Black's** turns it must answer **every** empty point, in increasing order, and also the pass. To keep this
  small, a Black node can name a *default* that answers many Black stones at once. There are two kinds:
  - **A winning move.** A White move that still wins at once after any Black stone that captures nothing and isn't
    that point.
  - **A template.** A short stored strategy that must check again at each Black stone it covers.

  Every Black stone a default covers is still accounted for. For a winning move, one bit test confirms that no
  covered stone captures anything or lands on that point, and a proved lemma (`default_spec` in Sound.lean)
  shows that the move then still wins. For a template, the checker plays the template again after each covered
  stone and after the pass. Defaults save space, and the soundness proof covers every stone.

The tree is cut into **segments**. Each segment stores its exact starting position. A segment can be referred to
from later in the file, also under a rotation or mirror (`REF`). The checker rebuilds the position and compares it
exactly. Positions that come up again and again are stored only once this way.

A file may also **assume** a position (`ASSUME`): "this position is a White win, proved by another file". The
checker then accepts the position without a proof inside this file.

The byte format is in [certificates/format.md](../certificates/format.md).

## 4. The checker and its soundness proof

The checker is ordinary Lean code that runs as a compiled program.

| File | Role |
|---|---|
| [Bits.lean](../formal/PenteCert/Bits.lean) | Sets of points as six 64-bit words, and what each operation means bit by bit (some facts proved with `bv_decide`) |
| [Geo.lean](../formal/PenteCert/Geo.lean) | How the word operations read lines of the board: neighbors, captures, fives |
| [Abs.lean](../formal/PenteCert/Abs.lean) | A checker position as a game of `Spec.lean`, and what the checker's move, capture and win tests mean there |
| [Moves.lean](../formal/PenteCert/Moves.lean) | The checker's move is the move of `Spec.lean`; what the tests at a Black node mean |
| [Sym.lean](../formal/PenteCert/Sym.lean) | The 8 symmetries, proved to preserve legal moves and wins |
| [Check.lean](../formal/PenteCert/Check.lean) | `checkFile`: reads one certificate and checks it; `coversAll` |
| [Sound.lean](../formal/PenteCert/Sound.lean) | The soundness proof: if `checkFile` accepts a file and its assumptions are White wins, then its root is a White win (`WhiteWins`) |
| [Lanes.lean](../formal/PenteCert/Lanes.lean) | Checking many files in parallel and joining the results; the main theorems |
| [Runs.lean](../formal/PenteCert/Runs.lean) | An earlier route: joining the outputs of separate runs (one per reply class) |

"Sound" means: whatever the checker accepts is true. It does not mean the checker accepts every correct strategy.
A strategy written in some other way might be refused, but never wrongly accepted.

## 5. One run over all files

`leancheck --lanes N @final/all.lst` (in [Main.lean](../formal/Main.lean), `lanesMain`) does this:

1. It reads each file's list of assumed positions. This step is not trusted: a wrong list can only make a file
   fail.
2. It runs `checkFile` on every file, split over N threads.
3. It joins the results in list order (`joinLanes`). A file counts only if every position it assumes is the root
   of an earlier file that counted. If any file is rejected, or its assumptions aren't covered, it prints
   `NOT JOINED` and the first file that failed, and no theorem line.
4. It prints `JOINED n files, n roots`. If `coversAll` holds for the roots, it prints the line for
   `pente_solved_lanes`. If the roots include the position after K10 (Black to move), it prints the line for
   `pente_solved_any_pass_opened_lanes`.

The theorems in [Lanes.lean](../formal/PenteCert/Lanes.lean) say:

- `pente_solved_lanes`: if `checkLanes` returns roots `out` and `coversAll out` is true, then
  `PenteIsAWinForWhite`.
- `pente_solved_any_pass_opened_lanes`: if `checkLanes` returns roots `out` that include the position after K10,
  then `PenteIsAWinForWhiteAnyPass`.

`lanesMain` computes `checkLanes` with threads, so it is not literally the same Lean expression. That it computes
the same thing is checked by reading the code (a few dozen lines), not proved.

The order of `final/all.lst` puts every file after the files it depends on. Within that rule it is arranged so that
the 14 threads finish at about the same time. The last file is `kpass/k10.pcrt`. Its root is the position after K10
with Black to move, and it assumes the 54 reply positions. It adds the Black pass at the first turn.

## 6. The axioms

`lake env lean Axioms.lean` in `formal/` prints the axioms of the five main theorems
([results/axioms.txt](../results/axioms.txt)). Each one uses:

- Lean's 3 standard axioms: `propext`, `Classical.choice`, `Quot.sound`;
- 21 facts about bit vectors proved by `bv_decide`. They show up as axioms with `_native` in their names, because
  `bv_decide` checks its proof certificate with compiled code instead of the Lean kernel.

`Ref.meaning` in `Referee.lean` uses only the 3 standard axioms.

## 7. How the strategy was found (not part of the proof)

None of this needs to be trusted: the checker would refuse a wrong strategy.

1. **Search.** A solver written in Rust ([native/](../native/)) searched each of the 54 reply classes with
   proof-number search (df-pn). A neural network, KataPente, was used only to order the moves to try. The
   search took about 2,200 thread-hours in about 4,200 search runs. The answer White plays to each reply is in
   [results/replies.csv](../results/replies.csv).
2. **Writing.** The certificate writer (`pente certify`, [native/src/certify.rs](../native/src/certify.rs)) turned
   the solver's stored proofs into certificate files. Big replies were split into many files. Writing the
   certificates and N12's second solution took about 970 thread-hours together.
3. **Making it smaller.** Before the final run, 2,094 files were replaced by smaller ones or by ones with shorter
   wins, each checked by Lean on its own first. One method is to solve a single position again and *graft* the new,
   smaller proof in its place ([certificates/scripts/](../certificates/scripts/)). Which file replaced which is in
   [results/swap.tsv](../results/swap.tsv). After this the longest stored win ends on move 69. Here a move means a
   stone placed, counting both sides; passes don't count.
4. **The final check.** One run of the Lean checker over all 22,667 files: 6 hours 56 minutes on 14 threads, peak
   memory 917 MB, output in [results/lean.txt](../results/lean.txt).

The paper, [paper/pente.pdf](../paper/pente.pdf), tells this story with more numbers.
