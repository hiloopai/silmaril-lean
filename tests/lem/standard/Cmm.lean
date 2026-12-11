module

import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Standard.Cmm.Thms
meta import Silmaril.Logic.Lem.Standard.Cmm.Thms
import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked
meta import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Linked

/-! Check the Cmm prefix with intact imports and report the untouched closure separately. -/

open Silmaril.Logic.Lem Elaboration Recursion.Nominal

private def checked {α : Type} (r : Check α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw (IO.userError (reprStr e))

private def report {r D fs} (b : Check (DevelopmentWith r D fs)) : IO Unit :=
  match b with
  | .ok d => IO.println s!"Complete Cmm linked, {d.files.jobs.length} jobs"
  | .error e => do
    unless e.span.start.file == "examples/cpp/cmm.lem" && e.span.start.line ≥ 306 do
      throw (IO.userError (reprStr e))
    IO.println s!"Complete Cmm stopped at {e.span.start.line}:{e.span.start.column} — {e.message}"

private def hol (deps : Sources) (file text excerpt : String) : IO Unit := do
  let all ← checked (parseSources (deps ++ [(file, text)]))
  let .ok p := Standard.prepare .hol all (profile := Tests.Standard.mathematical .hol)
    | throw (IO.userError "HOL4 carrier preparation failed")
  let h := (Standard.Cmm.adapter p).hooks
  let after := ["library/pervasives.lem", "library/relation.lem"]
  let libs ← checked (parseSources (deps.filter fun x => !after.contains x.1))
  let extra := deps.filter fun x => after.contains x.1
  let .ok base := linkFilesWith _ _ h libs | throw (IO.userError "base library failed")
  let .ok pre := linkAfter h base (← checked (parseSources extra)) | throw (IO.userError "Relation failed")
  match linkAfter h pre (← checked (parseSources [(file, excerpt)])) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    let some proof := Standard.Cmm.verify? p b | throw (IO.userError "missing relational certificate")
    let std := Standard.Cmm.standardPart p
    unless (Directives.Cmm.checkHOL? p std b .countable).isSome &&
        (Directives.Cmm.checkHOL? p std b .minimal).isSome &&
        proof.order.decl.span.start.line == 132 && proof.prefixes.decl.span.start.line == 144 do
      throw (IO.userError "wrong or missing Cmm printer")
    unless (Traversal.check? (Standard.Cmm.traversalPart p) b ["Cmm", "apply_tree"]).isSome do
      throw (IO.userError "missing HOL4 tree certificate")
    let client ← checked (parseSources [("order_use.lem", "open import Pervasives Cmm
      val probe : set bool -> set (bool * bool) -> bool
      let probe s r = strict_total_order_over s r")])
    let .ok next := linkAfter h b client | throw (IO.userError "source caller failed")
    unless (next.world.lookup ["Order_use", "probe"]).isSome && (Standard.Cmm.orderPrinter? next).isSome do
      throw (IO.userError "missing caller or lost printer")
    IO.println "HOL4 prefix certified. The original strict_linear_order printer is ill-typed."
  for (src, replacement, line) in [
      ("relation_over s ord &&", "relation_over s ord ||", 132),
      ("`strict_linear_order`", "`linear_order`", 132),
      ("(a,b) IN r}", "(b,a) IN r}", 144)] do
    let fs ← checked (parseSources [(file, excerpt.replace src replacement)])
    let .error e := linkAfter h pre fs | throw (IO.userError s!"accepted mutation of {src}")
    unless e.span.start.line == line do throw (IO.userError (reprStr e))
  for (src, replacement, name) in [
      ("((relDefinedOn r) subset s)", "(s subset (relDefinedOn r))", "relOver"),
      ("isPartialOrderOn r s && isTotalOn r s", "isPartialOrderOn r s || isTotalOn r s", "isTotalOrderOn")] do
    let changed := extra.map fun (path, lib) => (path, lib.replace src replacement)
    let fs ← checked (parseSources (changed ++ [(file, excerpt)]))
    let .error e := linkAfter h base fs | throw (IO.userError s!"accepted changed {name}")
    unless e.span.start.line == 132 && e.message.contains ("Relation." ++ name) do
      throw (IO.userError (reprStr e))
  IO.println "Rejected all five mutations at the corresponding directives."
  report (linkAfter h pre (← checked (parseSources [(file, text)])))

private def isa (deps : Sources) (file text excerpt : String) : IO Unit := do
  let all ← checked (parseSources (deps ++ [(file, text)]))
  let .ok p := Standard.prepare .isabelle all (profile := Tests.Standard.mathematical .isabelle)
    | throw (IO.userError "Isabelle carrier preparation failed")
  let h := (Standard.Cmm.isabelle p).hooks
  let .ok pre := linkFilesWith _ _ h (← checked (parseSources deps)) | throw (IO.userError "library failed")
  match linkAfter h pre (← checked (parseSources [(file, excerpt)])) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok b =>
    unless (Shallow.value? b Standard.Cmm.key Standard.Cmm.orderScheme).isSome &&
        (Standard.Cmm.orderPrinter? b).isNone && (Directives.Cmm.checkIsabelle? b .countable).isSome &&
        (Directives.Cmm.checkIsabelle? b .minimal).isSome do
      throw (IO.userError "missing Isabelle definition or unexpected HOL printer")
    let inc := Component.left (a := Traversal.rules p.groups .isabelle) (b := p.rules) (D := p.types) rfl
    unless (Traversal.check? inc b ["Cmm", "apply_tree"]).isSome do
      throw (IO.userError "missing Isabelle tree certificate")
    IO.println "Isabelle prefix linked without the HOL4 order printer."
  report (linkAfter h pre (← checked (parseSources [(file, text)])))

public def main (args : List String) : IO Unit := do
  let [target, dir] := args | throw (IO.userError "expected hol or isabelle and a Lem checkout")
  let paths := ["pervasives", "basic_classes", "bool", "tuple", "maybe", "either", "function", "num",
    "map", "set", "list", "string", "word", "show", "sorting", "relation", "set_helpers"]
  let libs ← paths.mapM fun name => do
    let path := "library/" ++ name ++ ".lem"
    return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
  let file := "examples/cpp/cmm.lem"
  let text ← IO.FS.readFile (System.FilePath.mk dir / file)
  let excerpt := String.intercalate "\n" ((text.splitOn "\n").take 304) ++ "\n"
  match target with
  | "hol" => hol libs file text excerpt
  | "isabelle" => isa libs file text excerpt
  | _ => throw (IO.userError "unknown target")
