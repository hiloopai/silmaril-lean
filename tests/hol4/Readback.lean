module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Source
meta import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Source
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Compare live HOL4 readbacks with the inputs of the Lean theorem, then
check those same terms against the complete pinned source files. -/

open Silmaril.Logic HOL4 HOL4.FromLem Basic Lowering
open Lem.Library.Basic (Op)

-- As for the predicate supply, no external evaluator is provided.
-- The ground reader never needs to compute the ambient nominal vocabulary.
@[extern "hol4_test_no_nominal_name"]
private def key (x : Nominal) : QName := (Family.supply 0).lib.name x

@[extern "hol4_test_no_nominal_arity"]
private def ops (q : QName) := (Family.supply 0).ops q

private def lib : Library ops :=
  ⟨(Family.supply 0).lib.num, (Family.supply 0).lib.list, (Family.supply 0).lib.prod,
    key, (Family.supply 0).lib.arity, (Family.supply 0).lib.external⟩

example : lib = (Family.supply 0).lib := rfl
example : lib.Separated := (Family.supply 0).separated

private def inspect {reg w fs} (b : Lem.Elaboration.Build .hol reg w fs)
    (call v : Bool) (xs : List String) : Option Bool := do
  let f ← Lem.Shallow.value? b Source.functionKey Source.functionScheme
  let e ← Lem.Shallow.value? b Op.structural.key Op.structural.scheme
  let rs := Readback.instances b.world f.symbol e.symbol
  let k := Readback.claimKey call v
  if h : (b.claim? k).isSome then
    let c := Lem.Shallow.namedClaim b k h
    return (readClaim Client.plan lib (Source.functionDecl lib).target c rs xs).isSome
  else none

private def checkRows {reg w fs} (b : Lem.Elaboration.Build .hol reg w fs) (dir : String) : IO Unit := do
  for (call, thy) in [(false, "observeAuxiliary"), (true, "clientAuxiliary")] do
    let text ← IO.FS.readFile (System.FilePath.mk dir / (thy ++ ".fields"))
    let [first, second, ""] := text.splitOn "\n" | throw (IO.userError s!"wrong claim count in {thy}")
    for (v, row) in [(true, first), (false, second)] do
      let xs := row.splitOn " "
      let k := Readback.label call v
      unless xs == Readback.fields call v do
        throw (IO.userError s!"{thy}.{k} differs from the kernel-checked fields")
      unless inspect b call v xs == some true do
        throw (IO.userError s!"{thy}.{k} failed validation against the complete source")
      let wrong := xs.take 4 ++ (Readback.fields call (!v)).drop 4
      unless inspect b call v wrong == some false do
        throw (IO.userError s!"unexpected result for {thy}.{k} with the opposite body")

public def main (args : List String) : IO Unit := do
  let [dir, library] := args | throw (IO.userError "expected HOL4 readback directory and Lem library")
  let inputs := [("bool", library), ("basic_classes", library), ("observe", dir), ("client", dir)]
  let files ← inputs.mapM fun (name, path) => do
    let file := name ++ ".lem"
    return (file, ← IO.FS.readFile (System.FilePath.mk path / file))
  match Lem.Standard.linkSources .hol files (some Lem.Tests.Numbers.predicates) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok result =>
    let b := result.development
    IO.println s!"Linked {b.files.jobs.length} jobs and {b.obligations.length} obligations."
    checkRows b dir
    IO.println "Matched and validated all four native claims. Rejected all four swapped bodies."
