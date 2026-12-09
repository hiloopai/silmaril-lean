module

import Paths.SMT

open Silmaril.Machine.BNIL BnilVarint Paths
open Lean (Json toJson)

namespace Paths

def report (name : String) (lo hi : UInt64) (s : Path) (points : List UInt64) : Json :=
  Json.mkObj [
    ("name", toJson name), ("lo", toJson lo), ("hi", toJson hi),
    ("blocks", toJson (s.blocks.map fun (t, f, b) => [t, f, b])), ("steps", toJson s.steps),
    ("guards", toJson (s.guards.map Prod.snd)),
    ("events", toJson (s.trace.map fun e => [e.tag.toNat, e.op.code.toNat, e.addr.toNat, e.width])),
    ("initialized", toJson (cells.map s.memory.contains)),
    ("witnesses", toJson points)]

def generate (p : Program) (direct : Bool) (i : Nat) (name : String)
    (fault : Option UInt64 := none) : Result (Json × String) := do
  let lo := (cut i).toUInt64
  let hi := (cut (i+1) - 1).toUInt64
  let path ← summarize p lo direct
  let goals ← claims path (expected (i+1) direct)
  let corpus := cases.filterMap fun (x, d) =>
    if d == direct && lo ≤ x && x ≤ hi then some x else none
  let points := ([lo, lo + (hi-lo)/2, hi] ++ corpus).eraseDups
  if let some x := fault then
    if points.contains x then throw "mutant fault is a concrete witness"
  for x in points do
    (witness p direct x path goals).mapError fun msg => s!"input {x}: {msg}"
  return (report name lo hi path points, ← SMT.query name lo hi goals fault)

def changeBlock (p : Program) (id label : Nat) (edit : Block → Block) : Program :=
  ⟨p.functions.modify id fun fn =>
    {fn with blocks := fn.blocks.map fun b => if b.label == label then edit b else b}⟩

/-- Each valid mutant differs on just one interior input that is *not* a
    concrete witness. Both must pass witness checks but yield SAT in Z3. -/
def mutants (p : Program) : List (String × Program × Bool × Nat × UInt64) :=
  let guard := changeBlock p 0 4 fun b =>
    match b.term with
    | .condBr c y n =>
      let changed := Expr.binary .and c (.binary .ne (.var 64 1) (lit 129))
      {b with term := .condBr changed y n}
    | _ => b
  let special := (2^56 + 42 : Nat).toUInt64
  let store := changeBlock p 1 3 fun b =>
    let delta := Expr.cast .zext 8 (.binary .eq (.var 64 1) (lit special))
    {b with body := b.body.map fun
      | .store 1 en addr value => .store 1 en addr (.binary .add value delta)
      | stmt => stmt}
  [("changed_guard", guard, false, 1, 129), ("changed_store", store, true, 8, special)]

def controls (llil mlil : Program) : Result (Array String) := do
  let broken := changeBlock mlil 1 21 fun b =>
    {b with phis := b.phis.map fun phi => {phi with incoming := []}}
  let .error "invalid phi operands" := broken.validate | throw "corrupt phi missed"
  let path ← summarize llil 128 false
  let spec := expected 2 false
  let .error _ := claims {path with memory := path.memory.erase 4096} spec
    | throw "missing snapshot byte accepted"
  let .error _ := claims {path with trace := path.trace.swapIfInBounds 0 1} spec
    | throw "reordered events accepted"
  let mistagged := path.trace.modify 0 fun e => {e with tag := 1}
  let .error _ := claims {path with trace := mistagged} spec | throw "wrong tag accepted"
  let mut queries := #[]
  for (name, p, direct, i, x) in mutants llil do
    p.validate
    let calls := invocations fixtureABI fixtureLayout x direct
    let good ← runInvocations llil layout calls {} budget
    let bad ← runInvocations p layout calls {} budget
    unless good.state.trace != bad.state.trace do throw s!"{name} had no effect"
    let sameOutputs := good.returns == bad.returns &&
      (cells.take 17).all (fun a => good.state.memory[a]? == bad.state.memory[a]?)
    if name == "changed_guard" then
      unless sameOutputs && good.state.trace.size == 5 && bad.state.trace.size == 11 do
        throw "guard mutant must preserve codec outputs but add scratch traffic"
    else
      if sameOutputs then throw "store mutant failed to corrupt codec outputs"
    let (_, query) ← generate p direct i name (some x)
    queries := queries.push query
  return queries

end Paths

public def main (args : List String) : IO Unit := do
  let [fixture, output] := args | throw (IO.userError "expected fixture and output directory")
  let root ← IO.ofExcept (Json.parse (← IO.FS.readFile fixture))
  let dir := System.FilePath.mk output
  let queries ← IO.FS.Handle.mk (dir / "paths.smt2") .write
  let mut reports := #[]
  for tier in tiers do
    let p ← IO.ofExcept (importTier tier root)
    for direct in [false, true] do
      for i in List.range 10 do
        let mode := if direct then "helper" else "public"
        let name := s!"{tier.name}_{mode}_{i+1}"
        let (record, query) ← IO.ofExcept ((generate p direct i name).mapError (s!"{name}: " ++ ·))
        reports := reports.push record
        queries.putStr query
  IO.FS.writeFile (dir / "paths.json") ((Json.arr reports).pretty ++ "\n")
  let negatives ← IO.ofExcept (controls (← IO.ofExcept (importLLIL root))
    (← IO.ofExcept (importMLILSSA root)))
  IO.FS.writeFile (dir / "controls.smt2") (String.join negatives.toList)
  IO.println "Lean witness comparisons passed. Rejected malformed phi, missing byte, wrong tag and reordered stores."
