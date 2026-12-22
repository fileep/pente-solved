import PenteCert
open PenteCert
/-- `leancheck FILE...`: checks the files in order as `checkAll` does (each may use the roots before it), reading one
    at a time. Exit 0 if all are accepted. -/
partial def go : List String → Array Pos → UInt32 → IO (Array Pos × UInt32)
  | [], known, bad => return (known, bad)
  | x :: xs, known, bad => do
    let f ← IO.FS.readBinFile x
    let t0 ← IO.monoMsNow
    match checkFile known f with
    | some (ms, root, n) =>
      IO.println s!"ACCEPTED {ms} {n} anchors {f.size} bytes {(← IO.monoMsNow) - t0} ms"
      go xs (known.push root) bad
    | none =>
      IO.println s!"REJECTED {x} {(← IO.monoMsNow) - t0} ms"
      go xs known 1

/-- The positions a file says it assumes (its `0x41` records), read without checking anything else. It only tells the
    lanes check what each file may assume: a wrong list can make a file fail, never pass wrongly. -/
def assumedOf (f : ByteArray) : Array Pos := Id.run do
  if f.size < 16 then return #[]
  let mut o := 16 + 2 * u16 f 14
  let mut out : Array Pos := #[]
  for _ in [0:f.size] do
    if o ≥ f.size then break
    let t := u8 f o
    if t = 0x53 then
      match readPos f (o+1) with
      | none => break
      | some (_, o3) => o := o3 + 4 + u32 f o3
    else if t = 0x41 then
      match readPos f (o+1) with
      | none => break
      | some (p, o3) => out := out.push p; o := o3
    else if t = 0x4D then o := o + 5 + u32 f (o+1)
    else break
  return out

abbrev Res := Array Pos × Option (List Nat × Pos × Nat)

/-- One lane: the files whose index is `l` modulo `n`, one at a time. -/
def lane (fs : Array String) (n l : Nat) : IO (Array (Nat × Res)) := do
  let mut res := #[]
  for i in [0:fs.size] do
    if i % n == l then
      let x := fs[i]!
      let f ← IO.FS.readBinFile x
      let t0 ← IO.monoMsNow
      let k := assumedOf f
      let r := checkFile k f
      match r with
      | some (ms, _, m) => IO.println s!"ACCEPTED {x} {ms} {m} anchors, assumes {k.size}, {f.size} bytes {(← IO.monoMsNow) - t0} ms"
      | none => IO.println s!"REJECTED {x} {(← IO.monoMsNow) - t0} ms"
      res := res.push (i, (k, r))
  return res

/-- `leancheck --lanes N FILE...`: `checkLanes` (theorem `pente_solved_lanes`) with the files checked in N threads. -/
def lanesMain (n : Nat) (xs : List String) : IO UInt32 := do
  let fs := xs.toArray
  let ts ← (List.range n).mapM fun l => IO.asTask (prio := .dedicated) (lane fs n l)
  let mut all : Array (Option Res) := (List.replicate fs.size none).toArray
  for t in ts do
    match ← IO.wait t with
    | .ok res => for (i, r) in res do all := all.set! i (some r)
    | .error e => throw e
  let rs := all.toList.filterMap id
  if rs.length != fs.size then
    IO.println "LANES INCOMPLETE"; return 1
  let bad := rs.filter (·.2.isNone) |>.length
  match joinLanes rs #[] with
  | none =>
    -- the first file whose assumptions are not roots of earlier files (or that was rejected)
    let i := (List.range rs.length).find? (fun i => (joinLanes (rs.take (i+1)) #[]).isNone) |>.getD 0
    IO.println s!"NOT JOINED: {bad} rejected; first failing file {fs[i]!}"; return 1
  | some out =>
    IO.println s!"JOINED {fs.size} files, {out.size} roots"
    if coversAll out then IO.println "PENTE IS A WIN FOR WHITE (theorem pente_solved_lanes)"
    if out.contains startPos then IO.println "... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_lanes)"
    if out.contains opened then IO.println "... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_opened_lanes)"
    return 0

/-- The root moves in a line `ACCEPTED name [180, 93, 3] ...` of a lanes run. -/
def rootOfLine (l : String) : Option (List Nat) :=
  match l.splitOn "[" with
  | _ :: t :: _ => match t.splitOn "]" with
    | m :: _ :: _ => (m.splitOn ", ").mapM (·.toNat?)
    | _ => none
  | _ => none

/-- `leancheck --cover RUN...`: the last step for classes checked in separate runs (theorem `pente_solved_runs`). Each
    RUN is the saved output of one `--lanes` run. It counts only if it ends in `JOINED n files, n roots`, has n ACCEPTED
    lines and no other line; its roots are then read back, and the roots of all runs must cover Black's replies. This
    step trusts that the saved outputs are those of the runs; `--lanes` over all files at once does not need it.
    `--cover-pass FILE RUN...`: then also checks FILE, rooted after White's first stone, which may assume only roots of
    the counted runs (theorem `pente_solved_any_pass_opened_runs`). -/
def coverMain (xs : List String) (last : Option String := none) : IO UInt32 := do
  let mut out : Array Pos := #[]
  let mut bad := 0
  let mut files := 0
  for x in xs do
    let ls := (← IO.FS.lines x).toList.map (fun l => (l.trimAscii).toString) |>.filter (· ≠ "")
    let acc := ls.filter (·.startsWith "ACCEPTED ")
    let n := acc.length
    let roots := acc.filterMap fun l => (rootOfLine l).bind fun ms => (playRoot ms startPos).map fun p => (ms.length, p)
    if ls.getLast? == some s!"JOINED {n} files, {n} roots" && ls.length == n + 1 && roots.length == n && n > 0 then
      files := files + n
      -- only the positions after Black's first stone can cover a reply (`out` may be any part of the roots)
      for (k, r) in roots do if k == 2 then out := out.push r
    else
      IO.println s!"NOT COUNTED {x}: {n} accepted, {roots.length} roots read, {ls.length} lines"; bad := bad + 1
  -- the same test as in `coversAll`, cell by cell, to name what is missing
  let left := (List.range 361).filter fun c =>
    !(c == 180 || out.any fun a => (List.range 8).any fun s => sameUnder s (play opened c) a)
  IO.println s!"{xs.length - bad} runs, {files} files; Black's replies covered: {360 - left.length} of 360"
  if left ≠ [] then IO.println s!"not covered yet: {left}"
  if bad == 0 && coversAll out then
    IO.println "PENTE IS A WIN FOR WHITE (theorem pente_solved_runs)"
    match last with
    | none => return 0
    | some x =>
      let f ← IO.FS.readBinFile x
      let t0 ← IO.monoMsNow
      let k := assumedOf f
      -- `out` holds the roots after Black's first stone, all of them roots of counted runs
      match k.toList.filter (fun a => !out.contains a), checkFile k f with
      | [], some (ms, root, n) =>
        IO.println s!"ACCEPTED {x} {ms} {n} anchors, assumes {k.size}, {f.size} bytes {(← IO.monoMsNow) - t0} ms"
        if root == opened then
          IO.println "... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass_opened_runs)"; return 0
        IO.println s!"NOT JOINED: {x} is not rooted after White's first stone"; return 1
      | miss, some _ => IO.println s!"NOT JOINED: {x} assumes {miss.length} positions that are no roots of the runs"; return 1
      | _, none => IO.println s!"REJECTED {x} {(← IO.monoMsNow) - t0} ms"; return 1
  return 1

def main (a : List String) : IO UInt32 := do
  -- @FILE: the list of files, one per line
  -- --lanes N FILE...: the files checked in N parallel threads, then joined (pente_solved_lanes)
  let a ← a.flatMapM fun x => do
    if x.startsWith "@" then return (← IO.FS.lines (x.drop 1).toString).toList.filter (· ≠ "") else return [x]
  match a with
  | "--lanes" :: n :: rest => return ← lanesMain (n.toNat?.getD 1) rest
  | "--cover" :: rest => return ← coverMain rest
  | "--cover-pass" :: x :: rest => return ← coverMain rest (some x)
  | _ => pure ()
  let (known, bad) ← go a #[] 0
  if bad == 0 && coversAll known then IO.println "PENTE IS A WIN FOR WHITE (theorem pente_solved)"
  if bad == 0 && known.contains startPos then IO.println "... EVEN IF BLACK PASSES AT ONCE (theorem pente_solved_any_pass)"
  return bad
