module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Linked
meta import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Linked
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Compare live HOL4 readbacks with the inputs of the Lean theorem, then
check those same terms against the complete pinned source files. -/

open Silmaril.Logic HOL4 HOL4.FromLem Basic Lowering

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

private def checkDefinitions {ss} (d : Lem.Standard.Linked .hol ss) : IO (Readback.Wrapper d) := do
  let some u := Readback.wrapper? d | throw (IO.userError "wrong sameFunction declaration")
  for (name, neg, dict) in [("equal", false, true), ("unequal", true, true), ("samePair", false, false)] do
    let pair : Lem.Core.Ty 0 := .prod .bool .bool
    let check := Comparator.check d pair ["Observe", name] ⟨"observe", name⟩
    unless (check neg dict).isSome && (check (!neg) dict).isNone do
      throw (IO.userError s!"unexpected comparison for {name}")
  unless (Comparator.check d Source.functionType Source.functionKey Client.route.target true false).isNone do
    throw (IO.userError "sameFunction accepted as inequality")
  return u

private def checkRows {ss} {d : Lem.Standard.Linked .hol ss} (u : Readback.Wrapper d) (dir : String) : IO Unit := do
  for (call, thy) in [(false, "observeAuxiliary"), (true, "clientAuxiliary")] do
    let text ← IO.FS.readFile (System.FilePath.mk dir / (thy ++ ".fields"))
    let [first, second, ""] := text.splitOn "\n" | throw (IO.userError s!"wrong claim count in {thy}")
    for (v, row) in [(true, first), (false, second)] do
      let xs := row.splitOn " "
      let k := Readback.label call v
      unless xs == Readback.fields call v do
        throw (IO.userError s!"{thy}.{k} differs from the kernel-checked fields")
      let some checked := Readback.observation? lib u call v xs |
        throw (IO.userError s!"{thy}.{k} failed validation against the complete source")
      let wrong := xs.take 4 ++ (Readback.fields call (!v)).drop 4
      let refs := Readback.instances d.development.world u.exported.symbol u.eq
      unless (readClaim Client.plan lib (Source.functionDecl lib).target checked.source refs wrong).isNone do
        throw (IO.userError s!"unexpected result for {thy}.{k} with the opposite body")

/-- Both versions link with the same public type and caller syntax.
Only the original comparison relates the two distinct parameters. -/
private def checkMutation (files : Lem.Elaboration.Sources) : IO Unit := do
  let changed := files.map fun (file, text) =>
    (file, if file == "observe.lem" then
      text.replace "unsafe_structural_equality f g" "unsafe_structural_equality f f" else text)
  let .ok d := Lem.Standard.linkSources .hol changed (some Lem.Tests.Numbers.predicates)
    | throw (IO.userError "mutation must still link")
  unless (Lem.Shallow.value? d.development Source.functionKey Source.functionScheme).isSome &&
      (Readback.wrapper? d).isNone do
    throw (IO.userError "mutation must preserve the scheme and fail the body check")
  IO.println "Rejected a changed comparison with the original export type and callers."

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
    let u ← checkDefinitions result
    IO.println "Validated four generated comparisons and rejected the opposite polarities."
    checkRows u dir
    IO.println "Matched and validated all four native claims. Rejected all four swapped bodies."
    checkMutation files
