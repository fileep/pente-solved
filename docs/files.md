# Files

This page describes every part of the repository and of the certificate archive. For how the proof works, see
[proof.md](proof.md).

## Point numbers

Certificates and [results/lean.txt](../results/lean.txt) write points as numbers from 0 to 360:

    number = 19 × (19 − row) + column

`row` is the board row, from 1 to 19 counted from the bottom. `column` counts from 0 at A: A=0, B=1, …, H=7, J=8,
K=9, …, T=18 (there is no I). So A19 = 0, T19 = 18, K10 = 180 (the center) and T1 = 360.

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
| `j/<number>.pcrt` | a later position | A piece of a big reply's proof, numbered by the writer |
| `x/<id>.pcrt`, `c/<name>.pcrt` | a later position | Smaller extra pieces |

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

- `ACCEPTED <file> [<root>] <a> anchors, assumes <m>, <b> bytes <t> ms`: the file is correct. `<root>` is in
  point numbers, `<a>` is the number of stored positions, `<m>` the number of assumed positions, `<t>` the
  checking time.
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
| `Referee.lean` | Proves `Ref.meaning`: a proof of `WhiteWins` gives one strategy and one turn bound that beat every legal play of Black, judged by a separate referee. Run `lake env lean rules-review/Referee.lean` in `formal/` |
| `myrules.py` | The rules written again, separately, in Python |
| `gen.py` | Plays random games with `myrules.py` and writes the moves and the expected results |
| `RulesTest.lean` | Replays those moves with the Lean rules of `Spec.lean` |
| `cmp.py` | Compares the two |
| `mutant.py` | Seven deliberately wrong versions of the Python rules, to show the test catches them |
| `counts.json` | Counts from our run |

To run the rules test (the Lean step took 40 minutes in Lean's interpreter):

```
cd formal/rules-review && mkdir t && python gen.py
cd .. && lake env lean --run rules-review/RulesTest.lean rules-review/t/cmds.txt rules-review/t/lean.txt
cd rules-review && python cmp.py t/exp.txt t/lean.txt
python mutant.py "six does not win" 1000000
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
| `swap.tsv` | The 2,094 replaced files: old path, new path, SHA-256 of the new file, its size in bytes, its longest win |
| `order.txt` | The estimate used to order `all.lst` so that the 14 threads end together (10.64 h estimated; the run took 6.9 h) |
| `axioms.txt` | The output of `Axioms.lean` |
| `replies.csv` | Per Black reply: White's answer, the number of stored turns (`proof_nodes`), the move on which the longest stored win ends, the search time in thread-hours, and a note |
| `cover.txt`, `cover-pass.txt` | An earlier check by the separate-runs route (`--cover`, `--cover-pass`) |

`replies.csv` adds up to 2,547 thread-hours. 12 searches served two replies and are counted under both, so the
2,517 hours of the paper count each search once.

`cover.txt` and `cover-pass.txt` came from joining 54 saved outputs, one per reply class. Those outputs aren't
included, so these two files are a record only. The single run of `lean.txt` doesn't need them.

## paper/

`pente.pdf`: the paper.

## certificates/

- `format.md`: the certificate format, byte by byte, with the design decisions. Read its first note: it was
  written before the Lean checker existed, and the note says what changed.
- `scripts/`: the scripts of the last stage (re-solving, grafting, swapping, checksums, the final run), kept
  exactly as they were run. They use absolute paths of the authors' computer and tools that aren't included, so
  they are for reading, not for running. They are not needed to check the proof.

| Script | What it did |
|---|---|
| `final.sh` | Ran the final check: checksums, swaps, file order, the one Lean run |
| `hashes.sh` | Made and checked the SHA-256 lists |
| `order.py` | Ordered the file list so that every thread gets about the same work |
| `swap.py` | Put the replacement files of `swap/` into the list (`swap.tsv`) |
| `big.py` | Solved big or late parts of files again, to make them smaller |
| `trim.py`, `graft.js`, `aftercut.sh` | Found the positions that every late win of a file runs through, solved them again, and grafted the new proofs into the file |
| `kres.py`, `unst2.py` | Solved one position with the solver and wrote its certificate |
| `census.js`, `longlines.js` | Counted what the files hold, and the longest wins (`node census.js OUT.json @LIST`) |

## native/: the solver and the writer

A Rust crate (`pente`, edition 2024) with the solver (proof-number search), the certificate writer
(`pente certify`, `src/certify.rs`) and their tests. `native/certcheck/` is a separate small reader of the
certificate format in Rust, used to test the writer. `kernels/rollout.cu` is GPU code for an optional feature.
`strict-whitelist.txt` lists older proof files that the solver may still read in its strict mode.

The proof doesn't depend on any of this. The exact build command of the writer that made the certificates wasn't
recorded, and this copy of the crate wasn't build-tested. We only checked that every file the code includes exists.

## data/

Files the solver reads: `book-main.txt` (White's winning moves on the main line of the K10 J11 class, for the
solver's `--book` option), `weights.json` (weights of the solver's evaluation function) and `bench2.txt` (test
positions for timing the solver).

## License

Code (`formal/`, `native/`, `certificates/scripts/`): MIT, see [LICENSE](../LICENSE). The paper, the certificates
and the other files in `certificates/`, `data/` and `results/`:
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
