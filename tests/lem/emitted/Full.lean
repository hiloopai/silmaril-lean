module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Source
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Curry.Defs
meta import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Validate the same observations in the complete library link. -/

open Silmaril.Logic.Lem Standard VerifiedTargets.Emitted Core
open Library.Basic (Op)

private def inspect (isa : Bool) {ss} (d : Standard.Linked (Curry.target isa) ss)
    (rows : List Fields) : Option Bool := do
  let [x, y, z, q] := rows | none
  let b := d.development
  let f ← Shallow.value? b Curry.curryKey Curry.scheme
  let g ← Shallow.value? b Curry.testKey Curry.binary
  let e ← Shallow.value? b Op.structural.key Op.structural.scheme
  guard (f.key == Curry.curryKey && g.key == Curry.testKey && e.key == Op.structural.key)
  guard (b.files.jobs.any ToIsabelle.Basic.structuralJob && VerifiedTargets.retainSites d.foreignSites e.key)
  let jobs := b.files.jobs.filterMap definitionKey
  let k := ["Client", "different"]
  if h : f.key ∈ jobs ∧ g.key ∈ jobs ∧ (b.claim? k).isSome then
    let I := Curry.tableFor isa b.world f.symbol g.symbol e.symbol
    let lib := Subject.specialize f h.1 Curry.args
    let other := Subject.specialize f h.1 Curry.distinctArgs
    let client := Subject.specialize g h.2.1 Fin.elim0
    let assertion := Subject.claim (Shallow.namedClaim b k h.2.2)
    let keep := VerifiedTargets.retainSites d.foreignSites
    return (validateSymbols lib keep I (.id _) x).isSome &&
      (validateSymbols other keep I (.id _) y).isSome &&
      (validateSymbols client Curry.keepCurry I (.id _) z true).isSome &&
      (validateSymbols assertion Curry.keepTest I (.id _) q).isSome &&
      (validateSymbols lib keep I (.id _) y).isNone &&
      (validateSymbols client Curry.keepCurry I (.id _) (Curry.testFields isa true) true).isNone
  else none

public def main (args : List String) : IO Unit := do
  let [target, root, path] := args | throw (IO.userError "expected TARGET ROOT READBACK")
  let isa := target == "isabelle"
  unless target == Curry.profile isa do throw (IO.userError "unknown target")
  let names : List String := ["library/bool.lem", "library/basic_classes.lem", "library/function.lem", "client.lem"]
  let inputs ← names.mapM fun name => do
    return (name, ← IO.FS.readFile (System.FilePath.mk root / System.FilePath.mk name))
  let lines ← IO.FS.lines path
  match Standard.linkSources (Curry.target isa) inputs (some Tests.Numbers.predicates) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok d =>
    unless inspect isa d (lines.toList.map (·.splitOn " ")) == some true do
      throw (IO.userError "unexpected validation against complete sources")
    IO.println s!"{target} linked {d.development.files.jobs.length} jobs with {d.foreignSites.length} foreign sites"
