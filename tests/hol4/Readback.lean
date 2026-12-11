module

import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Consequence
meta import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback.Combined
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

-- A successful symbolic check transfers through any corridor covering the pinned model.
example {ss} {d : Lem.Standard.Linked .hol ss} (c : Readback.Comparisons d)
    (q : Lem.Shallow.NamedClaim d.development ["Combined", "together"]) xs
    (h : (c.readTogether? lib q xs).isSome)
    {R : Institution.Room} (t : Institution.Corridor (Lem.Development.plain.room d.signature) R)
    (cover : t.ModelExpansive) : R.Entails ∅ (t.sen (Lem.Development.assertion q.claim)) :=
  let r := (c.readTogether? lib q xs).get h
  (Lem.Development.native_target_iff q t cover).mp
    (c.source_together (L := lib) (Family.supply 0).separated r.val r.property)

private def checkDefinitions {ss} (d : Lem.Standard.Linked .hol ss) : IO (Readback.Wrapper d) := do
  let some c := Readback.comparisons? d | throw (IO.userError "wrong generated comparison")
  for index in Readback.Comparison.all do
    let x := c.exports lib index
    unless (Comparator.check d x.operand x.source x.name.key (!x.neg) x.checked.dict).isNone do
      throw (IO.userError s!"accepted opposite polarity for {x.name.key.name}")
  return c.sameFunction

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

/-- Continue the same linked project. One proposition uses all four checked names. -/
private def checkCombined {ss} (d : Lem.Standard.Linked .hol ss) (dir : String) : IO Unit := do
  let text ← IO.FS.readFile (System.FilePath.mk dir / "combined.lem")
  let .ok e := Lem.Standard.linkAfter d [("combined.lem", text)] | throw (IO.userError "continuation failed")
  let some c := Readback.comparisons? e | throw (IO.userError "missing comparisons in continuation")
  let k := ["Combined", "together"]
  let some q := (e.development.claim? k).attach | throw (IO.userError "missing combined claim")
  let claim : Lem.Shallow.NamedClaim e.development k := ⟨q.val, q.property⟩
  let lines ← IO.FS.lines (System.FilePath.mk dir / "combinedAuxiliary.fields")
  let [row] := lines.toList | throw (IO.userError "unexpected combined claims")
  let xs := row.splitOn " "
  let wrong := xs.map fun field => if field == "unequal" then "equal" else field
  unless (c.readTogether? lib claim xs).isSome &&
      (readClaim Readback.plan lib (c.signature lib) claim c.refs wrong).isNone do
    throw (IO.userError "unexpected comparison in the combined claim")
  IO.println "Checked all four named calls together. Rejected equality in place of inequality."

/-- Only the 31 ground library assertions are evaluated. The native callback
records a label only after proving the emitted proposition in its own theory. -/
private def checkLibrary {ss} (d : Lem.Standard.Linked .hol ss) (dir : String) : IO Unit := do
  for (owner, thy, count) in [("Bool", "lem_bool", 22), ("Basic_classes", "lem_basic_classes", 9)] do
    let labels ← IO.FS.lines (System.FilePath.mk dir / (thy ++ "Auxiliary.claims"))
    let claims := d.development.claims.filter fun c => c.key.head? == some owner
    let keys := labels.toList.map fun k => [owner, k]
    unless labels.size == count && claims.map (·.key) == keys do
      throw (IO.userError s!"unexpected {owner} assertions")
    for c in claims do
      unless (c.kind matches .assertion) && c.run do
        throw (IO.userError ("unexpected result for " ++ ".".intercalate c.key))
    IO.println s!"Matched {count} proved HOL4 assertions to {owner} labels and ground results."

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
    checkCombined result dir
    checkLibrary result dir
