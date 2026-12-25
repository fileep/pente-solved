# Pente is solved: White wins

**Result.** In free-rule Pente on the standard 19 × 19 board, the first player (White) can force a win. White opens on
the center point K10. Whatever Black does after that, White wins, even if Black is allowed to pass on any turn,
the first one included.

**Proof.** The result is proved by computer. A solver found a winning strategy for White. A writer stored it as
22,667 certificate files (31 GB). A checker, written in the proof assistant [Lean 4](https://lean-lang.org) and
proved sound in Lean, then checked all of the files in one run. That run ended with:

```
JOINED 22667 files, 22667 roots
PENTE IS A WIN FOR WHITE (theorem pente_solved_lanes)
... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_opened_lanes)
```

The paper is [paper/pente.pdf](paper/pente.pdf). The certificates are in the
[v1.0 release](https://github.com/fileep/pente-solved/releases/tag/v1.0) of this repository (one 1.25 GB file).
A copy of the certificates and of this repository is archived at Zenodo:
[doi.org/10.5281/zenodo.25620734](https://doi.org/10.5281/zenodo.25620734).

## Contents of this README

1. [The rules](#the-rules)
2. [Results in numbers](#results-in-numbers)
3. [How the proof works, in short](#how-the-proof-works-in-short)
4. [What you have to trust](#what-you-have-to-trust)
5. [Check it yourself](#check-it-yourself): quick trials (about 10 minutes) and the full check (about 7 hours)
6. [What is in this repository](#what-is-in-this-repository)
7. [License](#license)

More detail: [docs/proof.md](docs/proof.md) (how the proof works) and [docs/files.md](docs/files.md) (every
file of the repository and of the certificate archive). The certificate byte format is in
[certificates/format.md](certificates/format.md).

## The rules

The theorem is about these rules. They are written out formally, with a plain-English guide for readers who don't
know Lean, in [formal/PenteCert/Spec.lean](formal/PenteCert/Spec.lean). That one file is all you need to read to
judge what the theorem claims.

1. The board is 19 × 19. White moves first, and White's first stone goes on the center point, K10.
2. On each turn a player places one stone on an empty point.
3. "Free rule": there is no restriction on White's second stone (tournament rules restrict it; these rules do not).
4. **Passes.** Black may pass on any turn, including the first. White never needs to pass.
5. **Captures.** Placing a stone so that exactly two of the opponent's stones lie between it and another of your
   stones, in a line, captures those two (a "pair"). One stone can capture several pairs at once. Moving into such a
   position yourself is safe: it does not get your own stones captured.
6. **Winning.** A player wins at once by making five or more in a row (six or more also counts) or by capturing a
   fifth pair.
7. **Draws** (a full board, or two passes in a row, which can't happen because White never passes) count as not
   a White win, the same as a Black win.

The numbers match the list at the top of `Spec.lean`. That list says it follows a note `docs/lab/rules-signoff.md`.
The note isn't included. Its rules are these, except that it did not let Black pass on the first turn; the
stronger statement at the end of `Spec.lean` allows that too. The Lean files are kept exactly as they were checked, so their
comments still mention such notes.

Points are named as on a Pente board: columns A to T without I, rows 1 to 19 from the bottom. So K10 is the center.

## Results in numbers

| | |
|---|---|
| Statements proved | `PenteIsAWinForWhite` (Black places a stone after K10) and `PenteIsAWinForWhiteAnyPass` (Black may also pass at once), both defined in `Spec.lean` |
| Theorems that prove them from the run | `pente_solved_lanes` and `pente_solved_any_pass_opened_lanes` (in `Lanes.lean`) |
| Black's first replies covered | all 360, through the 8 symmetries of the board (54 different up to symmetry) |
| Certificate files | 22,667 files, 31,077,682,282 bytes (31 GB); 1,254,019,132 bytes (1.25 GB) as a `tar.xz` |
| Longest win in the stored strategy | ends on move 69 (we did not try to find the shortest possible) |
| Final Lean check | one run over all files: 24,964 s (6 h 56 min) on 14 threads, 91 thread-hours, peak memory 917 MB |
| Second Lean check | the same command with the checker rebuilt from `formal/` as published here, 24 Dec 2026: all 22,667 files accepted and joined ([results/rerun.txt](results/rerun.txt)) |
| Search for the strategy | about 2,200 thread-hours (about 4,200 search runs), on a laptop with an Intel i7-1260P (see note) |
| Writing the certificates, and N12's second solution | about 970 thread-hours together |
| Lean | version 4.36.0, no Mathlib; `lake build` of the checker takes about 1.5 minutes |

Per Black reply (White's answer, size, longest line, search time): [results/replies.csv](results/replies.csv).
Its search times add up to 2,217 hours, because 12 searches served two replies and are counted under both; the
figure above (2,187, rounded to about 2,200) counts each search once. The run's start, end and program are in [results/run.txt](results/run.txt).

## How the proof works, in short

1. **The claim.** [Spec.lean](formal/PenteCert/Spec.lean) defines the rules and `WhiteWins g`: from position `g`,
   White can force a win. A proof of `WhiteWins` is a finite tree, that is, a complete strategy in which every line of
   play ends in a White win.
2. **Certificates.** Each certificate file stores part of White's strategy from one position, its *root*. At White's
   turns the file stores White's move. At Black's turns it answers every legal Black stone and the Black pass.
   Repeated positions are stored once and referred to, also when they appear again rotated or mirrored.
3. **Splitting into files.** The strategy is too big for one file, so it is cut into 22,667 files. A file may
   *assume* a position, which means "this position is a White win, proved by another file". 221 files assume
   something. All the others prove their root from scratch.
4. **The checker.** `checkFile` in [Check.lean](formal/PenteCert/Check.lean) reads one file and checks every
   stored move against the rules. [Sound.lean](formal/PenteCert/Sound.lean) proves in Lean that if `checkFile`
   accepts a file, its root really is a White win, given that its assumed positions are.
5. **Joining.** The files are checked in parallel. The results are then joined in list order: a file counts only if
   every position it assumes is the root of an earlier file that counts ([Lanes.lean](formal/PenteCert/Lanes.lean)).
   Last comes the file for "Black passes at once" (`kpass/k10.pcrt`), which assumes the 54 reply positions.
6. **The theorems.** If the join succeeds and its roots cover every Black reply up to symmetry (`coversAll`),
   the theorem `pente_solved_lanes` gives `PenteIsAWinForWhite`. If the roots include the position after K10
   with Black to move (the root of `kpass/k10.pcrt`), `pente_solved_any_pass_opened_lanes` gives the stronger
   `PenteIsAWinForWhiteAnyPass`. That file does the covering itself: it answers all 360 Black stones, through
   symmetry, from the 54 assumed reply positions, and it also answers the pass. The checking program prints each
   theorem's line only when its condition holds.

The solver and the writer are not part of the proof. A wrong strategy would simply be rejected by the checker.
For the full story, see [docs/proof.md](docs/proof.md).

## What you have to trust

- **Lean**: its kernel, its compiler and runtime. The checker runs as compiled code.
- **The rules**: that [Spec.lean](formal/PenteCert/Spec.lean) says what Pente is.
- **The short program that reads the files and runs the checker** ([formal/Main.lean](formal/Main.lean),
  `lanesMain`). It computes exactly what the theorem's conditions ask for. That it does so is checked by reading
  it, not proved in Lean.
- **The axioms.** Each of the five main theorems uses Lean's 3 standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`) plus 21 bit-vector facts proved with `bv_decide`. Those 21 facts are checked by compiled code
  (that's what the `_native` in their names means). The full list is in
  [results/axioms.txt](results/axioms.txt).
- **The computer**: the operating system and the hardware that ran the check.

You do **not** have to trust the solver, the certificate writer, or any of the scripts.

## Check it yourself

### What you need

- [elan](https://github.com/leanprover/elan), Lean's version manager. It installs Lean 4.36.0 by itself from
  [formal/lean-toolchain](formal/lean-toolchain).
- For the certificates: about 1.3 GB of disk space for the download, plus 31 GB to unpack everything, and `tar` with
  `xz` support. Quick trials need only a little space.
- `sha256sum` (Linux, macOS with coreutils, or Git Bash on Windows) to check the files.

### Step 1: build the checker

```
git clone https://github.com/fileep/pente-solved.git
cd pente-solved/formal
lake build
```

This builds the checker program `formal/.lake/build/bin/leancheck` (`leancheck.exe` on Windows) and checks every
proof in `formal/PenteCert/`, which takes about 1.5 minutes.

A successful build is not enough by itself, because Lean also builds proofs left unfinished with `sorry` (with a
warning). So also print the axioms of the five main theorems (`pente_solved`, `pente_solved_lanes`,
`pente_solved_any_pass_lanes`, `pente_solved_any_pass_opened_lanes`, `pente_solved_any_pass_opened_runs`):

```
lake env lean Axioms.lean
```

The output must be identical to [results/axioms.txt](results/axioms.txt). Each theorem must list only `propext`,
`Classical.choice`, `Quot.sound` and the 21 `_native` facts, and in particular no `sorryAx`.

The comments in `Spec.lean` name the theorems `pente_solved` and `pente_solved_any_pass` (in `Sound.lean`, files
read one after another). The final run uses their parallel forms `pente_solved_lanes` and
`pente_solved_any_pass_opened_lanes`, which prove the same two statements.

### Step 2: download the certificates

From the [v1.0 release](https://github.com/fileep/pente-solved/releases/tag/v1.0), download `pente-certificates.tar.xz` and
`pente-certificates.tar.xz.sha256`, then check the download:

```
sha256sum -c pente-certificates.tar.xz.sha256
```

The SHA-256 is `a8c332b01d4232b2c6213ae420b5ff36b2c8c5d84ffae78e6066a4f3e115dbe9`.
The archive holds the 22,667 certificate files under `classes/`, `swap/` and `kpass/`. It also holds two lists:
`final/all.lst` (the files, in the order the check reads them) and `final/sha256.txt` (one checksum per file).
Copies of both lists are in [results/](results/).

### Step 3a: quick trials (about 10 minutes)

You don't need to unpack the whole archive for these. In an empty folder, take out only the lists and one reply's
files. `tar` reads through the whole archive to find them (22 seconds on our laptop):

```
mkdir trial && cd trial
tar -xJf ../pente-certificates.tar.xz final/ classes/T10/ swap/T10/
sha256sum -c --ignore-missing final/sha256.txt
```

**One file.** Most files assume nothing, so they can be checked on their own:

```
path/to/formal/.lake/build/bin/leancheck --lanes 1 classes/T10/p/S10.pcrt
```

This takes a few seconds and prints

```
ACCEPTED classes/T10/p/S10.pcrt [180, 189, 182, 188] 3842 anchors, assumes 0, 654248 bytes ... ms
JOINED 1 files, 1 roots
```

`[180, 189, 182, 188]` is the file's root: the moves from the empty board, as point numbers. They are K10 T10 M10
S10, so White K10, Black T10, White M10, Black S10 (see [docs/files.md](docs/files.md#point-numbers)). The file
proves that White wins from there. The theorem lines don't appear, because one file doesn't cover every reply.

**One whole reply.** The files for Black's reply T10, in the order of the full list:

```
grep -E '^(classes|swap)/T10/' final/all.lst > t10.lst
path/to/formal/.lake/build/bin/leancheck --lanes 4 @t10.lst
```

This checks 189 files (229 MB) and should end with `JOINED 189 files, 189 roots`. With 4 threads it takes
3 to 5 minutes. For other replies use the same pattern with their name, except N12, whose files are in
`classes/N12new/` and `swap/N12/` (see [docs/files.md](docs/files.md#the-certificate-archive)).

**A damaged file is refused.** Change one byte of a copy and check the copy:

```
cp classes/T10/p/S10.pcrt bad.pcrt
printf '\xff' | dd of=bad.pcrt bs=1 seek=400000 conv=notrunc
cmp -l classes/T10/p/S10.pcrt bad.pcrt
path/to/formal/.lake/build/bin/leancheck --lanes 1 bad.pcrt
```

`cmp -l` prints `400001 0 377`: byte 400,001 (counted from 1) changed from 0 to 255 (377 in octal).

It prints `REJECTED bad.pcrt` and `NOT JOINED`.

### Step 3b: the full check (about 7 hours)

In an empty folder, unpack everything (31 GB), check the files, and run the checker over the full list:

```
mkdir full && cd full
tar -xJf ../pente-certificates.tar.xz
sha256sum -c final/sha256.txt
path/to/formal/.lake/build/bin/leancheck --lanes 14 @final/all.lst > lean.txt
tail -3 lean.txt
```

`14` is the number of threads; use what your computer has. The work is about 91 thread-hours, so with 4 threads
expect roughly a day. The output has one `ACCEPTED` line per file and must end with the three lines quoted at the
top of this README. Our output is [results/lean.txt](results/lean.txt) (one line per file, with its time). The
run needs less than 1 GB of memory.

**Splitting the work.** You can also check the 54 replies in separate runs, at different times or on different
computers, and join the saved outputs at the end:

```
mkdir runs
for c in $(cut -d/ -f2 final/all.lst | grep -v '\.pcrt$' | sed 's/new$//' | sort -u); do
  grep -E "^(classes/${c}(new)?|swap/${c})/" final/all.lst > runs/$c.lst
  path/to/formal/.lake/build/bin/leancheck --lanes 4 @runs/$c.lst > runs/$c.txt
done
path/to/formal/.lake/build/bin/leancheck --cover runs/*.txt
path/to/formal/.lake/build/bin/leancheck --cover-pass kpass/k10.pcrt runs/*.txt
```

Each run takes minutes to a few hours, depending on the reply (see the per-file times in
[results/lean.txt](results/lean.txt)). When all 54 outputs are there, the `--cover` step prints
`PENTE IS A WIN FOR WHITE (theorem pente_solved_runs)`. With only some of them, it prints how many replies are
covered (one reply class covers 4 or 8 of the 360) and a list of those not yet covered, and exits with code 1.
The `--cover-pass` step does the same and then checks the pass file (198 MB, about 15 to 45 minutes), printing
`... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_opened_runs)`. So `--cover` alone is optional.
Our outputs are [results/cover.txt](results/cover.txt) and [results/cover-pass.txt](results/cover-pass.txt). This
route has one more thing to trust: that the saved outputs really are those of the runs. The single run doesn't
need that.

### Other checks in this repository

- [formal/rules-review/](formal/rules-review/) holds two more ways to look at the rules.
  - **`Referee.lean`** proves that the theorem really gives White one strategy. That strategy wins against every
    legal play of Black, passes included, within a bounded number of turns, as judged by a separate referee.
    It uses only the 3 standard axioms. Run `lake env lean rules-review/Referee.lean` in `formal/`.
  - **A rules test** compares the Lean rules with rules written separately in Python, on 206,256 moves and 1,610
    passes. It also includes seven deliberately wrong rules (`mutant.py`) that it should catch. See
    [docs/files.md](docs/files.md#formalrules-review) for the commands; the Lean step takes about 40 minutes.

## What is in this repository

| Folder | What it holds |
|---|---|
| [formal/](formal/) | The Lean project: the rules, the checker, its soundness proof, the theorems, and `Main.lean`, the program that runs the check |
| [results/](results/) | The output of the final check, the file list and checksums, and per-reply statistics |
| [paper/](paper/) | The paper, `pente.pdf` |
| [certificates/](certificates/) | The certificate format (`format.md`) and the scripts of the last stage, kept as they were run |
| [native/](native/) | The solver and the certificate writer, in Rust (not needed to check the proof) |
| [data/](data/) | Data files the solver reads |

Every file is described in [docs/files.md](docs/files.md).

**Version note.** The checker program of the final run was built from an earlier version of `formal/`. The version
here adds only the `--cover-pass` option and the theorem `pente_solved_any_pass_opened_runs` (in `Main.lean`,
`Runs.lean` and `Axioms.lean`). The rules, the checker, the soundness proof and `--lanes` are unchanged. To get
the exact sources of the run's program, undo that change from the repository's top folder:
`git apply -R docs/run-version.diff`. The SHA-256 of our program is in [results/run.txt](results/run.txt). It
identifies our binary only: a rebuild from the same sources isn't expected to give the same bytes, so compare
what the program prints, not checksums.

Some code comments cite notes under `docs/lab/`, which are not included. They were the author's working notes. The
rules they mention are the ones listed above and in `Spec.lean`, and `docs/lab/cert-format.md` is
[certificates/format.md](certificates/format.md).

## License

- Code (`formal/`, `native/`, `certificates/scripts/`): MIT, see [LICENSE](LICENSE).
- The paper, the certificates, and the other files in `certificates/`, `data/` and `results/`:
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
