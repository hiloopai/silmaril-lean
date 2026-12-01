/-! Compiled comparator for the measured-text benchmark. `bench.py native` appends this file
to the definitions of Queries.lean and compiles the result; it is not a kernel measurement.

Arguments: `rep query data a b look edit col split`, where `data`, `a` and `b` are files
(`a ++ b = data`). The input files are read and packed into canonical `KBytes` before any
timer starts. The driver prints `build_ns,query_ns,result`; `build_ns` covers `Rep.ofBytes`
(both halves for `join` and `joinCounts`), and `query_ns` covers the query on the built value.
Inputs stay referenced until the end, so a query neither frees nor updates them in place; the
query's own intermediate values (for example the joined text) are freed inside the timer. -/

end MeasuredText

open Silmaril MeasuredText

def packFile (path : String) : IO KBytes := do
  let bytes := (← IO.FS.readBinFile path).toList
  let rec chunks (fuel : Nat) (bs : List UInt8) : List Nat :=
    match fuel with
    | 0 => []
    | fuel + 1 => if bs.isEmpty then [] else KBytes.leVal (bs.take 4096) :: chunks fuel (bs.drop 4096)
  return KBytes.ofChunks 4096 bytes.length (chunks bytes.length bytes)

def timed {β : Type} (work : Unit → β) : IO (β × Nat) := do
  let start ← IO.monoNanosNow
  let result := work ()
  let stop ← IO.monoNanosNow
  return (result, stop - start)

def showCounts (c : Counts) : String := s!"{c.1}/{c.2.1}/{c.2.2}"

def showLine : Option Bytes → String
  | some l => s!"{l.length}:{(l.map UInt8.toNat).sum}"
  | none => "none"

def build {σ : Type} (R : Rep σ) (src : KBytes) : Option σ :=
  if h : src.wf = true then some (R.ofBytes src h) else none

def get {β : Type} : Option β → IO β
  | some x => pure x
  | none => throw (IO.userError "ill-formed source")

def runRep {σ : Type} (R : Rep σ) (query : String) (data a b : KBytes)
    (look edit col split : Nat) : IO Unit := do
  let (s, buildNs) ← timed fun _ => build R data
  let s ← get s
  -- Keep the inputs alive until the end, so a timed query never frees them (reference
  -- counting would otherwise free a structure inside the timer, at its last use).
  let keep ← IO.mkRef (s, data, a, b)
  let out ← match query with
    | "counts" => do
      let (c, ns) ← timed fun _ => R.counts s
      pure (buildNs, ns, showCounts c)
    | "line" => do
      let (l, ns) ← timed fun _ => R.line? s look
      pure (buildNs, ns, showLine l)
    | "edit" => do
      let (r, ns) ← timed fun _ => R.editQuery s edit col " Q ".toUTF8.toList
      pure (buildNs, ns, s!"{showCounts r.1} {showLine r.2}")
    | "join" => do
      let (ab, ns0) ← timed fun _ => (build R a, build R b)
      let (x, y) := (← get ab.1, ← get ab.2)
      let keepHalves ← IO.mkRef (x, y)
      let (r, ns) ← timed fun _ => R.joinQuery x y split
      discard keepHalves.get
      pure (ns0, ns, s!"{showCounts r.1} {showLine r.2}")
    | "joinCounts" => do
      let (ab, ns0) ← timed fun _ => (build R a, build R b)
      let (x, y) := (← get ab.1, ← get ab.2)
      let keepHalves ← IO.mkRef (x, y)
      let (c, ns) ← timed fun _ => R.counts (R.join x y)
      discard keepHalves.get
      pure (ns0, ns, showCounts c)
    | _ => throw (IO.userError "unknown query")
  discard keep.get
  IO.println s!"{out.1},{out.2.1},{out.2.2}"

public def main (args : List String) : IO Unit := do
  let [rep, query, dataPath, aPath, bPath, look, edit, col, split] := args
    | throw (IO.userError "expected rep query data a b look edit col split")
  let num (s : String) : IO Nat := match s.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"not a number: {s}")
  let (data, a, b) := (← packFile dataPath, ← packFile aPath, ← packFile bPath)
  let (look, edit, col, split) := (← num look, ← num edit, ← num col, ← num split)
  let go {σ : Type} (R : Rep σ) := runRep R query data a b look edit col split
  match rep with
  | "flat" => go flat
  | "lines" => go lines
  | "chunks" => go chunks
  | "ktokLines" => go ktokLines
  | "listKtok" => go listKtok
  | "ktokKtok" => go ktokKtok
  | "klbytes" => go klbytes
  | "kwbytes" => go kwbytes
  | _ => throw (IO.userError "unknown representation")
