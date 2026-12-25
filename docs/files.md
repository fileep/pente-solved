# Files

This page describes every part of the repository and of the certificate archive. For how the proof works, see
[proof.md](proof.md).

## Point numbers

Certificates and [results/lean.txt](../results/lean.txt) write points as numbers from 0 to 360:

    number = 19 × (19 − row) + column

`row` is the board row, from 1 to 19 counted from the bottom. `column` counts from 0 at A: A=0, B=1, …, H=7, J=8,
K=9, …, T=18 (there is no I). So A19 = 0, T19 = 18, K10 = 180 (the center) and T1 = 360.

In `Spec.lean` a point is a pair (x, y) from 0 to 18, and the checker turns point number c into
(c mod 19, c div 19). So y = 0 is row 19. Which way y runs doesn't matter for the theorem, because the rules are
the same when the board is mirrored.

A file's root is written as the moves from the empty board, in this numbering. For example `[180, 189, 182, 188]`
is K10 T10 M10 S10: White K10, Black T10, White M10, Black S10. After a capture a point can be played again, so the
same number can appear twice.

## The certificate archive

`pente-certificates.tar.xz` from the [v1.0 release](https://github.com/fileep/pente-solved/releases/tag/v1.0). It is 1,254,019,132 bytes and
31 GB unpacked, with 22,669 entries: 22,667 certificate files plus two lists.

| Path | What it holds |
|---|---|
| `final/all.lst` | The 22,667 certificate files in the order the check reads them, one path per line |
| `final/sha256.txt` | The SHA-256 of every certificate file, for `sha256sum -c` |
| `classes/<reply>/` | The files for one Black first reply, 54 folders (L10 … T19). N12's folder is `classes/N12new/`, because N12 was solved a second time and the newer, smaller solution is used |
| `swap/<reply>/` | 2,094 files that replaced files of `classes/` before the final run, because they are smaller or have shorter wins. [results/swap.tsv](../results/swap.tsv) says which file each one replaced |
| `kpass/k10.pcrt` | Black passes on the first turn. Root: K10, Black to move. It assumes the 54 reply positions |

Files of a reply folder, for example `classes/T10/`:

| File | Root | Role |
|---|---|---|
| `top2.pcrt` | K10, then the reply (White to move) | Stores White's answer and assumes the position after it |
| `top3.pcrt` | K10, the reply, White's answer (Black to move) | Answers every second Black stone and the pass. Stones that need a file of their own are assumed, and proved by the files below |
| `p/<point>.pcrt` | …, then Black's second stone on `<point>` | The strategy after that stone |
| `j/<number>.pcrt` | the reply, or any later position | A piece of a big reply's proof, numbered by the writer |
| `x/<id>.pcrt`, `c/<name>.pcrt` | a later position | Extra pieces (116 `x/` files in 14 folders, 34 `c/` files in L11) |

Six replies (L10, M11, N11, O10, O11, T15) have no `top2` or `top3` file. All their files are in `j/` (plus `x/`
for N11 and O11), and their two highest-numbered `j/` files have the roots that `top2` and `top3` would have. For
example `classes/L10/j/03197.pcrt` has root `[180, 181]` and `j/03196.pcrt` has `[180, 181, 142]`.

Only the roots inside the files matter to the checker. The names are just bookkeeping.

The files are binary, in the format of [certificates/format.md](../certificates/format.md) (version 1, rules 2:
Black may pass).

## formal/: the Lean project

Build with `lake build` (Lean 4.36.0, from `lean-toolchain`; no other packages). This builds the library
`PenteCert` and the program `leancheck`.

| File | What it is |
|---|---|
| `PenteCert/Spec.lean` | **The rules and the claim.** Written for readers who don't know Lean |
| `PenteCert/Bits.lean`, `Geo.lean`, `Abs.lean`, `Moves.lean`, `Sym.lean` | The checker's board model and the proofs that it matches `Spec.lean` (see [proof.md](proof.md#4-the-checker-and-its-soundness-proof)) |
| `PenteCert/Check.lean` | The checker: `checkFile` and `coversAll` |
| `PenteCert/Sound.lean` | The soundness proof, and the theorems `pente_solved` and `pente_solved_any_pass` (files read one after another) |
| `PenteCert/Lanes.lean` | Parallel checking and joining; the theorems `pente_solved_lanes`, `pente_solved_any_pass_lanes`, `pente_solved_any_pass_opened_lanes` |
| `PenteCert/Runs.lean` | Joining separate runs; `pente_solved_runs`, `pente_solved_any_pass_opened_runs` |
| `PenteCert.lean` | Imports all of the above |
| `Main.lean` | The program `leancheck` (below) |
| `Axioms.lean` | Prints the axioms of the five main theorems: `lake env lean Axioms.lean` |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Build settings |

`leancheck` usage:

| Command | What it does |
|---|---|
| `leancheck --lanes N FILE…` | Checks the files in N threads, then joins them in the given order. Used for the final run |
| `leancheck FILE…` | Checks the files one after another, each allowed to use the roots of those before it |
| `leancheck --cover RUN…` | Joins the saved outputs of separate `--lanes` runs (theorem `pente_solved_runs`) |
| `leancheck --cover-pass FILE RUN…` | The same, then also checks FILE rooted after K10 (theorem `pente_solved_any_pass_opened_runs`) |

`@LIST` in place of file names reads the names from LIST, one per line. Output lines of `--lanes`:

- `ACCEPTED <file> [<root>] <a> anchors, assumes <m>, <b> bytes <t> ms`: the file is correct, given the `<m>`
  positions it assumes. Only a final `JOINED` line means that every assumption was proved by another file. `<root>` is in
  point numbers. `<a>` counts the stored positions and the assumed ones together (a `top2` file says
  "2 anchors, assumes 1"), `<m>` is the number of assumed positions, and `<t>` is the checking time.
- `REJECTED <file> <t> ms`: the file is not a correct certificate.
- `JOINED <n> files, <r> roots`, or `NOT JOINED: …` with the first file that failed.
- `PENTE IS A WIN FOR WHITE (theorem …)` and `... EVEN IF BLACK PASSES AT ONCE (theorem …)`, printed only when the
  theorem's condition holds.

The exit code is 0 only if every file was accepted and joined. (Without `--lanes`, the `ACCEPTED` lines leave out
the file name and the assumption count.)

### formal/rules-review/

A second look at the rules, independent of the checker.

| File | What it is |
|---|---|
| `Referee.lean` | Proves `Ref.meaning`: a proof of `PenteIsAWinForWhiteAnyPass` (`WhiteWins Game.start`) gives one strategy and one turn bound that beat every legal play of Black. It reuses `Legal`, `Game.play` and `WinningMove` from `Spec.lean`, and models the flow of the game separately: turns, passes, draws, and a referee that declares the result. Run `lake env lean rules-review/Referee.lean` in `formal/` (about 2 seconds). It prints the axioms of four theorems; the line for `Ref.meaning` lists only `propext`, `Classical.choice` and `Quot.sound` |
| `myrules.py` | The rules written again, separately, in Python |
| `gen.py` | Plays random games with `myrules.py` and writes the moves and the expected results |
| `RulesTest.lean` | Replays those moves with the Lean rules of `Spec.lean` |
| `cmp.py` | Compares the two |
| `mutant.py` | Seven deliberately wrong versions of the Python rules, to show the test catches them |
| `counts.json` | Counts from our run |

To run the rules test (Python 3; `gen.py` takes about 1.5 minutes, the Lean step about 40 minutes in Lean's
interpreter). On Windows, write `python` instead of `python3`.

```
cd formal/rules-review && mkdir t && python3 gen.py
cd .. && lake env lean --run rules-review/RulesTest.lean rules-review/t/cmds.txt rules-review/t/lean.txt
cd rules-review && python3 cmp.py t/exp.txt t/lean.txt
for m in "six does not win" "three stones captured too" "one direction missing" "six pairs needed" \
         "one move counts at most 7 pairs" "edge closes a bracket" "moving into a bracket loses"; do
  python3 mutant.py "$m" 1000000
done
```

The test covers 206,256 moves and 1,610 passes. `cmp.py` should report 377 differences, all of kind `M`. They are
moves on an empty board, which cannot happen after White's first stone. Each wrong rule should make some moves
differ. The names of the seven are the keys of `M` in `mutant.py`. Use a limit that covers all moves
(`1000000`): the wrong rule "one move counts at most 7 pairs" differs on none of the first 100,000 moves, but on
418 of all 206,256.

## results/: records of the final run

| File | What it is |
|---|---|
| `lean.txt` | The output of the final run: one `ACCEPTED` line per file, then the three final lines |
| `mem.txt` | Memory and CPU of that run, every 5 minutes: peak memory, current memory, CPU hours so far |
| `all.lst`, `sha256.txt` | The same as `final/all.lst` and `final/sha256.txt` in the archive |
| `swap.tsv` | The replacements: old path, new path, SHA-256 of the new file, its size in bytes, its longest win (see below) |
| `order.txt` | The estimate used to order `all.lst` so that the 14 threads end together (10.64 h estimated; the run took 6.9 h) |
| `axioms.txt` | The output of `Axioms.lean` |
| `replies.csv` | Per Black reply: White's answer, the number of stored turns (`proof_nodes`), the move on which the longest stored win ends, the search time in thread-hours, and a note |
| `cover.txt`, `cover-pass.txt` | An earlier check by the separate-runs route (`--cover`, `--cover-pass`) |
| `run.txt` | The final run: command, program checksum, start and end time, threads, memory, result |
| `rerun.txt` | The second run, with the checker rebuilt from this repository's `formal/`: command, program checksum, times, result |

`swap.tsv` has 2,115 rows for 2,100 old paths. When a file was replaced more than once, its last row counts.
6 rows are for an older N12 folder that the final list doesn't use (`classes/N12/j/00373`, `00417`, `00516`,
`00517`, `00550`, `02723`). Rows whose new file isn't in `all.lst` were candidates that weren't used, so a few
rows show longest wins above 69. The 2,094 rows whose new file is in `all.lst` are the files of `swap/`, and none
of them has a win later than move 69.

`replies.csv` adds up to 2,217 thread-hours. 12 searches served two replies and are counted under both, so the
paper's figure (2,187, rounded to about 2,200) counts each search once.

The `proof_nodes` of `replies.csv` add up to 5,372,131,599 stored turns. The pass file `kpass/k10.pcrt`, which has
no row, stores another 42,261,583, for 5,414,393,182 in all (the paper's 5.41 billion).

`cover.txt` and `cover-pass.txt` came from joining 54 saved outputs, one per reply class. Those outputs aren't
included, so these two files are a record only. The single run of `lean.txt` doesn't need them. The README shows
how to repeat this route.

## paper/

`pente.pdf`: the paper.

## certificates/

- `format.md`: the certificate format, byte by byte, with the design decisions. Read its first note: it was
  written before the Lean checker existed, and the note says what changed.
- `scripts/`: the scripts of the last stage (re-solving, grafting, swapping, checksums, the final run), kept
  exactly as they were run. They use absolute paths of the author's computer and tools that aren't included, so
  they are for reading, not for running. They are not needed to check the proof.

| Script | What it did |
|---|---|
| `final.sh` | Ran the final check: checksums, swaps, file order, the one Lean run |
| `hashes.sh` | Made and checked the SHA-256 lists |
| `order.py` | Ordered the file list so that every thread gets about the same work |
| `swap.py` | Put the replacement files of `swap/` into the list (`swap.tsv`) |
| `big.py` | Solved big files, and files with late wins, again from their roots, to make them smaller or their wins shorter |
| `trim.py`, `graft.js`, `aftercut.sh` | Found the positions that every late win of a file runs through, solved them again, and grafted the new proofs into the file |
| `kres.py`, `unst2.py` | Ran the solver on one position. They leave the solver's output (`run.out`, `t-proofs.bin`), from which `big.py`, `trim.py` and `aftercut.sh` wrote the certificate with `pente certify` |
| `census.js`, `longlines.js` | Counted what the files hold, and the longest wins (`node census.js OUT.json @LIST`) |

## native/: the solver and the writer

A Rust crate (`pente`, edition 2024) with the solver (proof-number search), the certificate writer
(`pente certify`, `src/certify.rs`) and their tests. `native/certcheck/` is the earlier Rust checker of the
certificate format (crate `pente-certcheck`; its `Cargo.toml` still calls itself the reference checker). The writer
uses its code to encode, write and compact files, and the tests use it. It is not part of the proof. `kernels/rollout.cu` is GPU code for an optional feature.
`strict-whitelist.txt` lists older proof files that the solver may still read in its strict mode.

The proof doesn't depend on any of this. The exact build command of the writer that made the certificates wasn't
recorded, and this copy of the crate wasn't build-tested. We only checked that every file the code includes exists.

## data/

Files the solver reads: `book-main.txt` (White's winning moves on the main line of the L11 class, written for its
mirror image J11, for the
solver's `--book` option), `weights.json` (weights of the solver's evaluation function) and `bench2.txt` (test
positions for timing the solver).

## License

Code (`formal/`, `native/`, `certificates/scripts/`): MIT, see [LICENSE](../LICENSE). The paper, the certificates
and the other files in `certificates/`, `data/` and `results/`:
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
