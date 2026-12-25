# Proof certificates: format v1, checker and emitter (as built, 6-7 Dec 2026)

> **Read this first (note added for this repository, 22 Dec 2026).** This is the design note of the certificate
> format, written on 6-7 December 2026 (the rules-2 part of section 1 was added on 13 December) for a Rust checker
> (`native/certcheck/`), before the Lean checker existed.
> The byte layout of section 2 is what the certificates use, with rules = 2 in the header (see section 1). What
> changed since:
>
> - **Only the Lean checker counts.** The proof uses `checkFile` in `formal/PenteCert/Check.lean`. Where this
>   note calls the Rust checker trusted or official, or says the Lean port or the rules sign-off is still to do,
>   it is out of date. The rules are those of `formal/PenteCert/Spec.lean`.
> - **What the Lean checker accepts.** Header version 1, rules 2 (Black may pass) and claim 1. An `ASSUME` record
>   is allowed only for a position that is the root of an earlier file in the list
>   (`formal/PenteCert/Lanes.lean`). There is no test of measures.
> - **Rust-only limits.** The limits 2^26 and 400 and exit code 3 belong to the Rust checker only.
> - **Old examples.** The worked example in section 2 and the test files in `native/certcheck/tests/golden/` use
>   rules 1, which the Lean checker refuses.
> - **Missing notes.** The `docs/lab/` notes cited below were the author's working notes and are not in this
>   repository (`docs/lab/cert-format.md` is this file). The plan's `PenteCert/Rules.lean` became
>   `formal/PenteCert/Spec.lean`.
>
> For a shorter, current overview of what a certificate stores, see `docs/proof.md`, section 3.

Plan section 5f (docs/lab/assumptions-proof-plan.md). Everything clever is untrusted Rust (the emitter, `pente
certify`); the trusted checker does simple local checks only, so that its Lean port (plan 5e) stays small and fast.

Code: `native/certcheck/` (crate `pente-certcheck`, no dependencies; the checker) and `native/src/certify.rs`,
`native/src/cmds10.rs` (the emitter, feature `certify`, on by default). Tests: `native/certcheck/tests/`,
`native/tests/cert.rs` + `native/tests/cert/`.

## 0. Decisions in one place

1. **A certificate is a list of segments in topological order** (children first, the root's segment last). Each
   segment stores one exact position, its anchor, and a body: ONE item proving Player 1 wins from it. Inside a
   body, children follow inline (no node ids). The only explicit reference is `REF(s, t)`: "this position is anchor
   t's under symmetry s", t an EARLIER record; the checker compares the rebuilt position exactly. Every shared node
   is an anchor, and only anchors carry positions. Soundness is a forward induction over records.
2. **Player 2 nodes carry no moves.** The checker enumerates every empty cell in increasing order and consumes one
   slot per reply. A slot is an item, or the node's default: `DEF` (one reply), `DEFTO e` (every empty cell from
   here up to the RAW cell e, exclusive), `DEFREST` (all remaining).
3. **Two kinds of default.** `P2D d`: d is a winning move for Player 1 at the node, and a DEF reply must capture
   nothing and not be d (a purely local test, no play: section 3, DEF lemma). `P2T template`: an item stored once
   that must check, concretely, at the position after each DEF reply (Player 1's line after a pass, so
   zone-dropped replies are re-checked move by move, never assumed).
4. **The checker's rules are its own** (`rules.rs`): plain arrays, one neighbour function `step(c, d)`, the win
   test evaluated on the position before the move (`wins_at`), no hashing, no bit tricks, no engine code.
5. **ASSUME records** (no body) make a certificate conditional ("P1Wins(root) given P1Wins(assumptions)"); an
   assumption's measure must be below the root's, so assumptions discharged by other certificates cannot cycle.
   The checker prints them and exits 3, never 0.
6. **Holes are always rejected.** There is no "allow holes" switch in the trusted code; `certcheck stats` uses a
   separate untrusted walker whose result type cannot print ACCEPTED.

## 1. Rules (I1): the rules text, as the checker implements it

To be signed off by the owner against a published Pente rules text (the standard rules as published with the
commercial game and on pente.org; no download was possible here, so the text below was written from the
standard rules and must be compared with the printed text by the owner). The checker implements exactly this:

- **Board.** 19x19 points. Player 1 (who moves first) places the first stone on the centre point, K10.
- **Moves.** Players alternate; each places one stone on any empty point (the free opening: no restriction on
  Player 1's second stone).
- **Captures.** A player who places a stone so that it and another stone of its own enclose EXACTLY two adjacent
  enemy stones on a line (X O O X, horizontal, vertical or diagonal, any of the 8 directions) removes those two
  stones and scores one captured pair. One stone may capture in several directions at once. Only the player who
  moves captures: placing a stone into X _ O X (so that X O O X appears with the enemy outside) is safe.
- **Winning.** A player wins at once with five or more of its stones in an unbroken line (an overline wins), or by
  capturing five pairs.

Deviations from the printed tournament rules, deliberate: (a) the free opening (the tournament rule restricts
Player 1's second stone to 3 or more points from the centre; the whole project solves the free game); (b) no draw
rule (a certificate proves a Player 1 win; a full board is simply not one, and the checker rejects a Player 2 node
with no empty cell); (c) the five is tested through the placed stone only (see the bridging lemma).

**Rules 2 (13 Dec 2026): Player 2 may also pass.** Signed off in rules-signoff.md; new certificates should use it
(`pente certify --passes`; header rules = 2). A pass changes only the side to move. Player 1 never passes, so no item
mentions it. What a Player 2 node owes the pass:
- `P2D d`: nothing. d was checked as a win on this very board, and it still is one after a pass.
- `P2T`: the template must also check after the pass, all of its bytes.
- `P2` (no default): one more item after the last slot, proving P1Wins after the pass.

Rules 1 certificates keep their bytes and their meaning (no passes); the verdict line names rules 2 when it applies. A
pass leaves the measure unchanged, which is harmless: the measure is only used to keep assumptions below the root.
Code: `check_pass` in check.rs. Tests: native/certcheck/tests/passes.rs, with mutants 40 and 41 (a checker that forgets
the pass). The engine's independent re-checker (native/tests/cert/recheck.rs) knows rules 1 only.

Representation: cells `c = 19*y + x`, x the column 0..18 (letters A..T without I), y the row from the top (y = 0 is
row 19). A19 = 0, T19 = 18, A18 = 19, K10 = 180, T1 = 360. Engine cell to checker cell: `19*row_of(i) + col_of(i)`;
checker to engine: `idx(c % 19, c / 19)`.

```
Pos = { cells[361] in {0 empty, 1, 2}, cap1, cap2, to_move in {1, 2} }   (the WHOLE game state under rules 1)
legal(p, c)     = c < 361 && cells[c] == 0 && (c == 180 || the board has a stone)
step(c, d)      = the neighbour of c in direction d (DIRS8 = E W S N SE NW NE SW), None off the board
captures(p,c,d) = cells at 1, 2 steps are the enemy's and at 3 steps the mover's (read before the move)
count_caps      = the number of directions d with captures(p, c, d)
run(p,c,d)      = consecutive mover stones from c + d (c itself never read), at most 4
five_through    = some axis a: 1 + run(2a) + run(2a+1) >= 5
wins_at(p,c)    = cap[mover] + count_caps >= 5  ||  five_through        (on the position BEFORE the move)
play(p, c)      = place, remove every captured pair, add the pairs, pass the turn
```

Bridging lemmas (for the Lean statement and the owner):
- *wins_at before = the test after.* A move adds one stone of the mover at c and removes only enemy stones; an
  enemy stone and an empty cell both stop a run of the mover's stones, so the runs from c's neighbours are equal
  before and after, and the capture count after is cap + count_caps.
- *Five through the placed stone = any five on the board,* on positions reachable with no win so far: the mover's
  stones are added only by its own placements, so a five of the mover after its move goes through that move.
- *"An empty board allows only K10" = "move 1 must be K10":* the board is never empty after the first move (the
  capturing stone stays).
- *Finite game:* `measure = empties + 2 * (10 - cap1 - cap2)` drops by exactly 1 on every move (a capture adds 2
  empties and removes 2 from the bracket).
- *History independence:* under rules 1 the state is exactly {cells, cap1, cap2, to_move}, which is why exact
  position comparison (REF) is sound. A future rules id (for example the tournament rule, which depends on the move
  number) must define its full state, and `same_under` must compare all of it.

## 2. Format v1 (extension `.pcrt`)

All integers little-endian, fixed width.

```
HEADER (16 + 2n bytes)
  0   8  magic "PENTCERT"
  8   2  version = 1
  10  2  rules = 1 (section 1; anything else is refused)   [now 2, Black may pass: see the note at the top]
  12  1  claim = 1 (P1Wins: Player 1, who moves first, wins from the root; Player 1 is White)
  13  1  reserved = 0
  14  2  n = root length (0..=400; 0 = the empty board)
  16  2n root moves (checker cells), from the empty board: each legal, none winning
RECORDS, until END
  'S' 0x53 SEGMENT  position, u32 body_len (1..=2^26), body: exactly ONE item, exactly body_len bytes
  'A' 0x41 ASSUME   position (no body): an assumption; its measure must be below the root's
  'M' 0x4D META     u32 len (<= 2^26), len bytes (UTF-8 JSON from the emitter); skipped by the checker
  'E' 0x45 END      u64 anchor count (segments + assumptions); end of file must follow
POSITION
  u8 to_move (1|2), u8 cap1 (<= 4), u8 cap2 (<= 4), u16 n1, n1 x u16 Player 1 cells, u16 n2, n2 x u16 Player 2
  cells (each < 361; the writer sorts them, the checker does not require it)
ITEMS (first byte = tag)
  0x80|(m>>8), m&0xFF   P1 m      Player 1 plays m (must not win), ONE child item follows
  0x82|(m>>8), m&0xFF   P1WIN m   Player 1 plays m and wins at once
  0x01                  P2        Player 2 to move: one SLOT per empty cell, increasing
  0x02, u16 d           P2D d     the same, default: Player 1's winning move d (checked once at the node)
  0x07, u32 len, item   P2T       the same, default: the template item (len bytes)
  0x03, u8 s, u32 t     REF       the position equals anchor t's under symmetry s (s < 8, t < this record)
  0x0F                  HOLE      an unproved position (emitter output): always rejected
  0x06                  LEMMA     reserved (rejected in v1)
SLOTS (inside P2 / P2D / P2T only; read at the next empty cell not covered by a run)
  0x04                  DEF       this reply takes the default
  0x05, u16 e           DEFTO     every empty cell in [cell, e) takes the default (cell < e <= 361; e absolute)
  0x08                  DEFREST   every remaining empty cell takes the default
  any item              the item for the position after this reply (Player 1 to move)
```

A DEF slot means: for P2D d, the reply is not d and captures nothing (`count_caps(pos, r, 2) == 0`); for P2T, the
template item checks at `play(pos, r)` and is exactly `len` bytes; for P2 (no default), it is rejected. Run ends
are absolute raw cells, so a body written for one position still lines up at a position with one more stone
(templates), unless that stone sits exactly on one of its explicit replies.

REF semantics: anchor t's stored position a and the derived position d satisfy `a.cells[sym_cell(s, c)] ==
d.cells[c]` for every c, and equal to_move, cap1, cap2. The last anchor record must be a segment whose position
equals the root exactly. Unreferenced segments are allowed (checked, harmless; `stats` counts them).

**Symmetries** (board.rs:146-160, with u = x - 9, v = y - 9: `s & 4` mirrors u first, then `s & 3` quarter turns
(u, v) -> (-v, u)):

| s | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| image of (x,y) | (x,y) | (18-y,x) | (18-x,18-y) | (y,18-x) | (18-x,y) | (18-y,18-x) | (x,18-y) | (y,x) |

`sym_cell(s, c) = 19*y' + x'`; `sym_dir(s, d)` maps DIRS8 to DIRS8 and axes to axes.

**Worked example (golden g01, 71 bytes).** Root K10 K3 K9 K16 K8 G3 K11 N3 (cells 180 313 199 66 218 310 161 316):
Player 1 to move with the open four K8-K11.

```
header   50454E5443455254 0100 0100 01 00 0800 B400 3901 C700 4200 DA00 3601 A100 3C01
segment  53 01 00 00 0400 A100 B400 C700 DA00 0400 4200 3601 3901 3C01 02000000 828E    (P1WIN K12 = cell 142)
end      45 0100000000000000
```

## 3. What an accepted certificate proves (the Lean statement)

```
inductive P1Wins : Pos -> Prop
| win  : p.toMove = 1 -> legal p m -> winsAt p 1 m -> P1Wins p
| step : p.toMove = 1 -> legal p m -> ¬ winsAt p 1 m -> P1Wins (play p m) -> P1Wins p
| all  : p.toMove = 2 -> (∃ m, legal p m) -> (∀ m, legal p m -> ¬ winsAt p 2 m ∧ P1Wins (play p m)) -> P1Wins p
theorem sym_invariant : P1Wins (symPos s p) -> P1Wins p
theorem check_sound   : checkFile bytes = ok acc -> (∀ a ∈ acc.assumptions, P1Wins a) -> P1Wins (playRoot acc.rootMoves)
```

- **Item lemma.** If `check_item(anchors, buf, off, p)` succeeds and every anchor satisfies P1Wins, then P1Wins p.
  Induction on the recursion (depth <= 400; Lean: fuel). P1 gives `step`, P1WIN `win`, P2/P2D/P2T `all` (legal
  implies empty, every empty cell is visited; "some empty cell" gives the existential since an empty board has K10
  empty), REF uses `sym_invariant` and the anchor.
- **DEF lemma (P2D).** At the node, d is legal and `winsAt p 1 d`. Let r be empty, r != d, `count_caps p r 2 = 0`.
  Then q = play p r is p with cells[r] := 2 and the turn passed: d is still empty, so legal; Player 1's runs from
  d's neighbours read cells other than d, where r was empty before and is Player 2's after, and both stop a run, so
  five_through is unchanged; Player 1's capture patterns through d can only gain (an empty cell became an enemy
  stone; a cell that was Player 1's is unchanged); cap1 is unchanged. So `winsAt q 1 d`, the `win` case at q.
  About 60-100 lines of Lean; it replaces two plays per DEF reply by about 56 reads at the node.
- **Template DEF (P2T).** The template is an ordinary item checked at q, so the item lemma applies directly.
- **Segment lemma.** By induction on the record index: each segment's body checks under the earlier anchors, so
  its anchor satisfies P1Wins (assumptions by hypothesis). The last anchor is the root.
- **Symmetry lemma.** Reduces to the finite table fact `step (symCell s c) (symDir s d) = (step c d).map (symCell
  s)` (decidable over 8 x 361 x 8; tests/sym.rs checks it) plus generic reasoning; tests/sym.rs also checks the
  executable form `play (σP) (σm) = σ (play P m)` on threat-dense positions.
- **Composition.** A certificate with assumptions proves P1Wins(root) given them; since every assumption has a
  smaller measure than its certificate's root, discharging assumptions by other certificates is well-founded.

## 4. The reference checker: `native/certcheck`

```
Cargo.toml        no dependencies; [profile.release] overflow-checks = true; profiles mutants, certtest
src/rules.rs      TRUSTED (PenteCert/Rules.lean)  board, step, captures, runs, wins_at, legal, play, play_root, measure
src/sym.rs        TRUSTED (PenteCert/Sym.lean)    sym_uv, sym_xy, sym_cell, sym_dir
src/check.rs      TRUSTED (PenteCert/Check.lean)  tags, check_item / check_p1 / check_p2 / check_default / check_ref,
                                                  same_under, apply_segment / apply_assume / finish, check_file
src/main.rs       the `check` path is TRUSTED (open, run check_file in a 64 MB-stack thread, exit code); the rest not
src/write.rs      untrusted: encoders, slot runs, Writer
src/ast.rs        untrusted: parse / walk / edit / encode (tests, dump, corrupt)
src/census.rs     untrusted: the stats walker (counts, tolerates holes, never a verdict)
src/corrupt.rs    untrusted: 13 corruption kinds
src/sha256.rs     untrusted: digest of the bytes read (copy of the engine's)
```

Lean shape: pure functions `check_item(anchors, buf, off, pos, depth) -> Result<off, (off, Why)>`; the reply loop
of a Player 2 node keeps its whole state in (cell, run_end, off), the arguments of the Lean structural recursion
`checkSlots`; the file is a fold over records with state (root, anchors, assumed flags, segment count,
last-is-root). No counters, no hooks, no allow-holes flag. Mutants (`crate::mutant(k)`, feature `mutants`) are
constant false otherwise and fold away; the Lean port has none.

```
certcheck check CERT|-       ACCEPTED: P1Wins after "<root>" (S segments, B bytes, sha256 H, T s; build) -> exit 0
                             ACCEPTED GIVEN k ASSUMPTIONS ... (each listed)                              -> exit 3
                             REJECTED: <Why> at record i (file offset o) body offset b                    -> exit 1
                             I/O error, panic, failed thread join                                          -> exit 2
certcheck stats CERT... [--lean-factor 10,50] [--json OUT]
certcheck dump CERT [--lines N] [--at RECORD:OFFSET]   (--at: the stored position, the moves from it and the item
                                                     at that body offset, as a REJECTED line names them)
certcheck corrupt CERT --kind K --out BAD [--at BYTE]
```

Builds (all into native/target-cert, efficiency cores, low priority): the official checker is the standalone
release build `target-cert/release/certcheck.exe`; tests `--profile certtest`; mutants `--profile mutants
--features mutants` (target-cert/mutants/, and that binary refuses to run). The engine links certcheck only for the
item writer, the template test and the advisory in-process check; board.rs and the search never call it.

## 5. The emitter: `pente certify`

```
pente certify --free --root K10,N10[,...] [--proofs A.bin,B.bin] --out CERT|-
   [--no-check] [--holes FILE (CERT.holes)] [--stats FILE (CERT.json)]
   [--vcf-nodes 100000] [--vcf-depth 20] [--hint-first]
   [--repair-nodes 100000 (0 = census, no repairs)] [--repair-total 20000000] [--repair-gb 0.25]
   [--max-depth 200] [--max-bytes 4G] [--seconds S] [--anchor-min 1024] [--anchor-plays 20000]
   [--no-share] [--no-sym] [--memo-mb 64] [--no-templates] [--template-max 4096] [--p1-tries 1] [--no-shadow]
   [--allow-nonstrict-inputs] [--strict-whitelist FILE] [--load-proofs-uncertified] [--hash-inputs]
```

Exit 0: written, no holes, and the file re-read from disk ACCEPTED by the in-process checker (advisory; the
official verdict is `certcheck check`); 1: holes or REJECTED; 2: usage or a refused input; 3: written with no
holes but unchecked (`--no-check`, `--out -`). It refuses every infinite-board option (`refuse_ib_flags`), needs
`--free`, refuses `pass` in the root and `--attacker 2`.

**Inputs.** Each proofs file's header is read: the tournament rule, unknown tag bits and uncertified-mode flags
(unless `--load-proofs-uncertified`) are refused; then the hygiene gate (`check_input`: strict tags pass, untagged
files need the reviewed whitelist, non-strict tags need `--allow-nonstrict-inputs`). Without a gate (library,
tests) anything but a strict tag is refused unless allowed. Hints load as sorted u64s (`Hints::load_with`, 8 B per
proof with a best move, nothing dropped). The META record names the engine, features, date, root, files (size,
format, tag, admission text, SHA-256 with `--hash-inputs`) and the options.

**The walk** (depth-first on the real board, make / undo, a 512 MB-stack thread):
1. Share: the exact canonical form (8 symmetries, sorted stone lists in checker cells, from the engine's tables)
   hits the anchor map: `REF(compose(inv(t_A), t_Q), a)`. A memo hit (second occurrence of a small subtree) first
   writes the remembered bytes as a segment.
2. Player 1 to move: an immediate win (`P1WIN`, verified by make), else candidates in order, deduplicated, legal:
   the continuous-four solver's first move (capture threats on, kept across calls), each proofs file's hint
   (`unfold::hint`), the shadow's hints (below), the repair table's hint (`--hint-first`: files, shadow, VCF,
   repair); a candidate after which Player 2 wins at once is refuted. The first hole-free subtree is taken
   (`--p1-tries K`: the best of K by holes, then estimated plays). If none: one bounded strict df-pn repair (`Dfpn`
   with `TreeOpts::default().job` on a private table) and its move; else a HOLE (NoMove, AllRefuted, RepairFailed,
   Depth, Time, Cap, Blind).
   *Shadows* (plan 5c, the pass line replayed; on by default, `--no-shadow`): at a Player 2 node X with no winning
   cell for Player 1 where Player 1 wins after a pass (a hint proves flip(X), or its continuous-four template
   exists), every explicitly answered reply r gets the shadow S = flip(X), the position without r. Below, S
   follows the walk's moves by make / undo (Player 1's chosen moves and Player 2's explicit replies), and is dropped
   for a subtree when a move is occupied in S or ends S's game; at a Player 2 node without such a pass win the
   children inherit S plus their reply. At a Player 1 node the hints (files and repair table) at S propose a move.
   This is the engine's own replay of a pass proof against every reply (dfpn.rs `pass_template_move` and the
   replay `put`s), recovered when the replay steps' records are missing from the files (soft stores, evictions,
   partial seeds). The move is only a proposal: it is walked and checked like any other.
3. Player 2 to move: W = Player 1's winning cells (five cells and every capture cell, each verified by make; the
   engine's `winning_move` looks at captures only from 4 pairs, the checker at any count). If W
   is not empty: P2D d (preferring a d whose block still leaves Player 1 a win), explicit children for d and for
   Player 2's capturing replies, DEF elsewhere. If W is empty: the template (Player 1's continuous-four line after
   a pass, VCF only, no REFs, at most `--template-max` bytes) is tested with certcheck's own `check_item` at the
   position after every reply; with at least 2 fits the node is a P2T, the others get explicit children; else a P2
   with every reply explicit.
4. Anchors: a finished subtree with no hole and at least `--anchor-min` bytes or `--anchor-plays` estimated
   checker plays becomes a segment at once (postorder: every REF target comes first) and enters the anchor map;
   a smaller one enters the memo (bounded by `--memo-mb`). A subtree with a hole is never written as a segment
   nor shared, so a discarded candidate cannot make the certificate fail (its hole-free segments, if any, check
   and cost only bytes; `stats` counts them as unreferenced). The root's segment comes last.
5. Limits: `--max-depth`, `--seconds`, `--max-bytes` turn the rest of the walk into holes (the file stays
   well-formed). Output goes to CERT.tmp and is renamed.

Outputs: CERT; CERT.holes (one line per hole: `reason<TAB>root,path moves (usable as dfpn-tree --root, which now
takes commas)<TAB>depth<TAB>Chebyshev distance of the last move to the nearest other stone<TAB>repair MID`);
CERT.json (positions, node kinds, DEF and explicit counts, move sources, refuted candidates, VCF calls and nodes,
repairs, share hits with and without a symmetry, memo promotions, anchors, template tries / uses / instances /
misses, seconds). Hole workflow: certify, prove each `.holes` line with a strict dfpn-tree row, certify again with
the extra proofs files.

## 6. `certcheck stats`

Runs the untrusted census walker and, separately, the trusted checker for the verdict and the time. Per file: bytes;
segments (unreferenced ones and their bytes); items and bytes by kind; slots; positions checked (P1 / P2) and the
tree-equivalent count with REFs expanded (saturating u128, log2); share rate; REFs (with a symmetry); Player 2
nodes by kind, replies per node (mean, min, max), the default-covered share, template instances; explicit slots
per node (histogram 0, 1, 2-3, 4-7, 8-15, 16-63, 64+); default-less (P2) nodes with their replies and plays (the
number that sets N10's check time); depth; plays by where they happen; holes (first 10 sites); time, positions/s,
plays/s, MB/s; projected Lean time at each factor; the verdict.

## 7. Tests

How to run (all builds into native/target-cert, efficiency cores, low priority; test runs on core 15):

```
cd native/certcheck && CARGO_TARGET_DIR=../target-cert cargo build --offline --release        # the official checker
cd native/certcheck && CARGO_TARGET_DIR=../target-cert cargo test --offline --profile certtest
cd native/certcheck && CARGO_TARGET_DIR=../target-cert cargo test --offline --profile mutants --features mutants --test mutants
cd native && CARGO_TARGET_DIR=target-cert cargo test --offline --release --features <fast8 list> --test cert -- --test-threads=1 --nocapture
cd native && CARGO_TARGET_DIR=target-cert cargo test --offline --profile cert --test cert -- --test-threads=1   (default features)
cd native && sh tests/cert/accept.sh NAME ROOT,MOVES      (CLI acceptance: dfpn-tree, certify, certcheck check / stats / corrupt)
```

**certcheck** (the crate alone; no engine):
- `tests/rules.rs`, 11 tests: a hand-written table from the rules text (cell numbering; first move only K10; capture
  of exactly two, not X O X or X O O O X; every direction and several at once; nothing across the edge; the
  flanked gap is safe; five, overline, both diagonals; five pairs, 3 -> 5 at once; a five completed while
  capturing; play_root refuses illegal and winning moves; the measure drops by one per move).
- `tests/sym.rs`, 5 tests: bijections fixing K10, the group (closure, inverses), directions to directions and axes
  to axes, the step table fact for all 8 x 361 x 8, and `play(σP, σm) = σ(play(P, m))` plus legal invariance on
  threat-dense positions.
- `tests/golden.rs`, 6 tests: 13 true goldens g01-g13 (open four = the worked example byte for byte, four-three,
  Player 2 to move, 5th pair, overline from a legal root, both diagonals, safe gap, REF with symmetry 4, HOLE,
  template, ASSUME, two segments) and 18 false goldens f* (each valid under one broken rule or check), byte-compared
  with the committed files, verdicts in `tests/golden/golden.txt` (`CERT_BLESS=1` rewrites); AST round trip; the
  census agrees; every false golden's rejection (record, body offset) is located by `dump --at` on an item of the
  kind its reason names.
- `tests/corrupt.rs`, 3 tests: the 13 corruption kinds on every true golden (each kind applies to at least one; all
  rejected), 10 truncations per golden, 3000 random bit flips (no panic).
- `tests/mutants.rs` (feature `mutants`, profile `mutants`): 25 mutants, each killed by a verdict FLIP (a true golden
  rejected or a false golden accepted; the permissive ones only by false goldens); the mutant binary refuses to run.

**engine** (`native/tests/cert.rs`, feature `certify`):
- `rules::checker_rules_equal_engine_rules`: 40 threat-dense free games (winning moves mostly skipped, captures
  preferred, a quarter of the games by the border); at every 3rd ply and at every ply with 3+ pairs or a four, EVERY
  empty cell is played by both rule sets (win flag, all 361 cells, both capture counts, side to move compared);
  legal sets compared at every ply; coverage floors.
- `rules::injected_patterns_equal`: the rare patterns injected into cluttered positions (fives and overlines on
  every axis for both colours, 1-3 captures at once from 3 or 4 pairs, moves into flanked gaps, a quarter by the
  border), every empty cell compared, floors on every rare case.
- `rules::symmetry_tables_equal`: the engine's `tables().sym` / `sym_inv` equal certcheck's maps cell for cell.
- `recheck.rs`: an independent re-checker of the format built only on the engine (`Position`, make / undo,
  `winner`, `last_captured`, `tables().sym`); every golden, false golden, emitter output, corruption and random flip
  must get the same verdict from both checkers, and on each P2D DEF it asserts the DEF lemma on the real board.
- `e2e`: (a) 3 continuous-four wins found on the fly, certified with no hints, accepted by both checkers, counts
  equal, no garbage segments, every corruption rejected by both, 60 random flips each; (b) the quiet win
  K10 A1 K9 T1 L12 A19 M13 T19 (no VCF; strict df-pn proves it), proofs file saved with tag 0x0001, certified
  from it, 150 random flips; (c) no hints, no repairs: a hole at the root, a `.holes` line, rejected; (d) no hints,
  repairs on: accepted; (e) the Player 2-to-move root: accepted; (f) a mirror-symmetric root: a REF with s != 0,
  and templates shrink the certificate more than 4x; (g) a non-strict (0x0013) file refused unless allowed;
  (h) a planted hole under the farthest explicit reply: exactly that hole listed, rejected by both; (i) a far
  reply that really refutes (Player 2's 5th pair): the emitter's candidate is refuted, and a hand-made certificate
  answering it with the old line is rejected by both checkers (P2Wins at E10); (j) shadows: the (f) root and a
  strict file holding only the pass position's record (Player 1's O12): with no VCF, templates, repairs or
  sharing, every reply is a hole without shadows and only the replies on the shadow's line are holes with them;
  with the continuous-four solver after the hints the certificate is accepted by both checkers with most Player 1
  moves from the shadow; goldens re-checked.

Results of 6-7 Dec: section 9.

## 8. Later

Lemma steps (tag 0x06) once proved in Lean; `--threads` in the checker (read the file once; any worker error or
panic is REJECTED); a DAG-optimal anchor choice for medium certificates; skippable items (`ITEMLEN`) so templates
line up when a reply hits one of their explicit cells; Lean files PenteCert/{Rules,Sym,Spec,Check,Soundness}.lean
mirroring rules.rs, sym.rs and check.rs; compression outside the trusted base (an external zstd piped into
`certcheck check -`).

## 9. Results (7 Dec 2026, final code) and what is not done

Machine state: core 15 was free for part of the final runs (04:30-04:34; speeds below come from those) and starved
otherwise: an 8-thread proof job at below-normal priority on cores 8-15 leaves a low-priority test about one
quantum per scheduler boost, so a check that takes 0.02 s free takes about 2.4 s there. Wall times of starved runs
are not speeds, and `stats` projections taken then are not meaningful.

**certcheck** (profile certtest, final code): golden 6/6 (13 true + 18 false goldens byte-equal to their builders,
verdicts as in golden.txt, AST round trip, census, every false golden's rejection located by `dump --at`), rules
11/11, corrupt 3/3 (13 kinds on every true golden, 10 truncations each, 3,000 random flips: no panic, no hole
accepted), sym 5/5. Mutants (6 Dec run; rules.rs, sym.rs and check.rs are unchanged since): 2/2, all 25 mutants
killed by a verdict flip (M1 no captures: g04 and f11; M2 overline: g05; M3 / M4 diagonals: g07 / g06; M5 six
pairs: g04 and f12; M6 passive capture: g08 and f06; M11-M16 (Player 2 captures ignored, Player 2's 5th pair or
fives ignored, 1- and 3-stone captures, row wrap, a direction dropped): f11, f12, f13, f14, f15, f16, f21, f22;
M21-M34 (reply loop skipping cell 0 or 360, DEF tests dropped, self-REF, REF ignoring caps or side, last segment
not the root, Player 2 wins untested, template DEFs unchecked, P1WIN unchecked, occupied cells legal, any first
move): each flips its false golden); the mutant binary refuses to run.

**engine** (`--test cert`, 10 tests): fast8 features 10/10 in 12 s, default features 10/10 in 22 s (free core).
- differential rules, default size (40 threat-dense games, every empty cell played by both rule sets at every 3rd
  ply and at every ply with 3+ pairs or a four): 2,482 sampled plies, 772,286 cells, all equal, both builds;
  injected patterns, 3,000 trials (1,863 built): 651,871 cells, all equal, both builds.
- scaled up (`CERT_DIFF_GAMES=2000 CERT_INJECT_TRIALS=30000`, fast8; the same run of the default-feature build was
  still starved at hand-off, its log in native/target-cert/scratch/run2/big-default.log):
  2,000 games, 127,742 sampled plies, 39,707,395 cells, all equal; coverage: fives per axis (h, v, d, a) Player 1
  13,205 / 14,023 / 10,661 / 9,025, Player 2 13,306 / 12,523 / 9,541 / 9,414; overlines 4,841 / 4,534; 5th pairs
  84,097 / 88,479; captures per direction 22,472-27,580; touching the edge 39,371; flanked-gap moves 254,181.
  30,000 injected trials (18,618 built): 6,516,612 cells, all equal; fives per axis Player 1 1,203 / 1,196 / 933 /
  901, Player 2 977 / 1,168 / 534 / 907; overlines 740 / 574; 5th pairs 1,705 / 1,246; 3 -> 5 double captures
  1,263; captures per direction 1,218-1,476; by the edge 2,233; flanked-gap moves 7,456.
- symmetry tables equal; all 31 goldens get the same verdict from the engine re-checker.
- e2e (a): 3 continuous-four positions (22, 10 and 16 stones): 294 B (2 segments, one memo promotion), 120 B,
  191 B; accepted by both checkers; 13, 12 and 12 corruption kinds rejected by both; 180 random flips, verdicts
  equal (16 accepted, all inside META).
- (b) quiet win K10 A1 K9 T1 L12 A19 M13 T19 (df-pn 333 MID, proofs tag 0x0001): 198 B, 1 segment, 8 P2D + 1 P2T,
  3,138 DEF replies, 15 explicit; root move K11 from the file's hint; checked in 0.018-0.039 s (1,058 positions,
  124,609 `wins_at` tests: about 3-7 M tests/s); 150 flips equal (9 accepted, META). (c) hole `NoMove` at the
  root, rejected. (d) repairs (333 MID): accepted. (e) Player 2-to-move root: 200 B, accepted. (f) symmetric root
  with templates off and `anchor_min 8`: 11,601 B, 191 segments, 253 REFs all with a symmetry; with templates:
  212 B, 2 segments (55x smaller). (g) 0x0013 file refused. (h) planted hole under K11 A10 (distance 9): exactly
  one hole, `Blind`, rejected by both. (i) the hint's old line is refuted by Player 2's 5th pair (15 holes at a
  30k repair budget, so the certificate is rejected, correctly); the hand-made old-line certificate is rejected by
  both checkers with P2Wins at E10. (j) shadows, no VCF: 348 holes without shadows, 3 with them (the replies O12,
  O8, O13 on the shadow's line), 345 moves from the shadow; with the continuous-four solver after the hints: 0
  holes, 7,516 B, 96 segments, all 95 walked Player 1 moves from the shadow, accepted by both checkers.

**CLI acceptance** (`tests/cert/accept.sh`: `pente dfpn-tree` builds the strict proof on core 15, `pente certify
--free --proofs` writes the certificate with the advisory re-read check, the official standalone `certcheck.exe`
checks it, `stats`, then every applicable corruption must exit 1, and `dump --at` locates the flip-move
rejection): 4 roots, all
ACCEPTED by the official checker (exit 0): the quiet root (dfpn-tree: 72 proofs, strict tag) 945 B, 1 segment, 8
P2D + 1 P2T, root move from the file's hint; the symmetric root (4 proofs) 974 B, 2 segments, one REF with a
symmetry; two continuous-four roots (10 and 22 stones, one proof each) 869 B and 1,090 B (2 segments, a REF). About
730-800 B of each file is META. 50 corruptions (flip-move, drop-reply, false-win, bad-def, bad-ref where a REF
exists, extra-def, short-run, root-move, anchor-stone, end-count, trailing, truncate, hole) all exit 1 with
REJECTED; `dump --at` names each flip-move rejection's item and the moves to it (for example `K11(P1) N14(reply)
K12(P1) K13(reply)`, `P1WIN B19` at body offset 29 in the quiet certificate).

**Not done** (in order of use):
- Pilots on real strict proofs (rf-g8, rf-k11, h9, then N10 with `--max-bytes`): the census of default-less Player 2
  nodes that sets N10's size and check time; the shadows' yield on real replay-step gaps.
- Lean: nothing yet (Rules.lean first, as the sign-off text); calibrating the Lean factor by benchmarking compiled
  `play` / `wins_at`.
- Emitter refinements: shortest continuous four (iterative deepening) and a cache of continuous-four failures;
  Player 1 move choice by measured check cost; templates from table hints (they are continuous-four lines only);
  `--hints-gb` / `--hints-moveless`; peak RSS and seconds per stage in CERT.json; a memory cap for census runs
  (subtrees with holes stay in memory).
- Checker: `--threads`, a compact anchor store beyond about 5M anchors, `certcheck cat` (ASSUME records cover
  composition instead).
- The owner's sign-off of section 1 against the printed rules text.
