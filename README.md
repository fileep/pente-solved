# Pente is solved

White opens in the center and wins free-rule Pente on the 19 × 19 board against every reply, including passes.
The whole strategy, 22,667 certificate files, was checked in one run by a checker proved sound in Lean 4.
The paper is [paper/pente.pdf](paper/pente.pdf).

## Repeat the check

1. Download `pente-certificates.tar.xz` (1.25 GB, 31 GB unpacked) from the release of this repository and unpack it:
   `tar -xJf pente-certificates.tar.xz`. Its SHA-256 is
   `a8c332b01d4232b2c6213ae420b5ff36b2c8c5d84ffae78e6066a4f3e115dbe9`, also in `pente-certificates.tar.xz.sha256`.
   To check the unpacked files: `sha256sum -c final/sha256.txt`.
2. Install [elan](https://github.com/leanprover/elan). In `formal/`, run `lake build` (Lean 4.36.0, set by `lean-toolchain`; no Mathlib).
   This builds `formal/.lake/build/bin/leancheck`.
3. From the folder that holds `classes/`, `swap/`, `kpass/` and `final/`, run the program built in step 2:

   ```
   path/to/formal/.lake/build/bin/leancheck --lanes 14 @final/all.lst
   ```

   where 14 is the number of threads. It prints one `ACCEPTED` line per file and ends with

   ```
   JOINED 22667 files, 22667 roots
   PENTE IS A WIN FOR WHITE (theorem pente_solved_lanes)
   ... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_opened_lanes)
   ```

   On 14 threads of an Intel i7-1260P this took 7 hours and less than 1 GB of memory. Our output is `results/lean.txt`.
4. The axioms the theorems use: `lake env lean Axioms.lean` in `formal/` (our output: `results/axioms.txt`).
5. That the claim gives White a winning strategy: `lake env lean rules-review/Referee.lean` in `formal/`. It proves `Ref.meaning`:
   one strategy for White and one bound on the number of turns win against every legal play of Black, passes included,
   judged by a separate referee. It uses only Lean's three standard axioms. `formal/rules-review/` also holds a test that
   runs the Lean rules against rules written separately in Python (206,256 moves and 1,610 passes; the only 377
   differences are empty boards that cannot occur after the first move), and `mutant.py`, seven wrong rules that the
   test catches. To run it:

   ```
   cd formal/rules-review && mkdir t && python gen.py
   cd .. && lake env lean --run rules-review/RulesTest.lean rules-review/t/cmds.txt rules-review/t/lean.txt
   cd rules-review && python cmp.py t/exp.txt t/lean.txt
   python mutant.py "six does not win" 1000000
   ```

   The second line runs in Lean's interpreter and took 40 minutes. `cmp.py` should report 377 differences, all of them
   moves (`M`). Each wrong rule should make some moves differ; the names of the seven are the keys of `M` in `mutant.py`.

The program of our run was built from an earlier version of `formal/`. The version here adds only the
`--cover-pass` option and the theorem `pente_solved_any_pass_opened_runs` (in `Main.lean`, `Runs.lean` and `Axioms.lean`).
The rules, the checker, the soundness proof and `--lanes` are the same.

## Contents

- `formal/`: the rules (`PenteCert/Spec.lean`), the checker (`Check.lean`), its soundness proof (`Sound.lean`), and the
  theorem over all files in one run (`Lanes.lean`). `rules-review/` is described in step 5.
- `native/`: the solver and the certificate writer (the `certify` command), in Rust, with the data files it reads in
  `data/` and `native/`. `native/certcheck/` is a second reader of the certificate format, used in testing. The proof
  does not depend on either.
- `certificates/`: the file format (`format.md`, a design note from before the Lean checker; its first lines say what
  changed), and the scripts of the final run and of the last improvements, as they were run (absolute paths are from
  the author's computer). The earlier scripts that wrote most of the files are not included. `census.js` and
  `longlines.js` count what the files hold.
- `results/`: the 22,667 files of the final run (`all.lst`) with their checksums (`sha256.txt`); the run's output
  (`lean.txt`) and its memory and CPU use (`mem.txt`); the files that were replaced by smaller ones before the run
  (`swap.tsv`); earlier checks of the 54 replies in separate runs (`cover.txt`, `cover-pass.txt`); the estimate of
  each lane's work from those runs, used to order `all.lst` so the 14 lanes end together (`order.txt`; the run itself
  took 6.9 hours); the axioms (`axioms.txt`); and for each Black reply, White's answer, the number of stored turns, the
  longest line, and the solving time in thread-hours (`replies.csv`). A few searches served two replies and are
  counted under both, so that column adds up to 2,547 hours, while the paper's 2,517 counts each search once.

Comments in the code cite notes under `docs/lab/` that are not in this repository. `docs/lab/cert-format.md` is
`certificates/format.md`, and the rules of `docs/lab/rules-signoff.md` are listed in `formal/PenteCert/Spec.lean`.

Trusting the result needs Lean, the rules in `Spec.lean`, the small program that reads the files and runs the checker,
and the files themselves. It does not need the solver or the writer. The exact build command of the writer binary that
made the files was not recorded.

## License

Code (`formal/`, `native/`, `certificates/scripts/`): MIT, see `LICENSE`.
The paper, the certificates, and the other files in `certificates/`, `data/` and `results/`:
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
