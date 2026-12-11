module

import Silmaril.Logic.Lem.Directives.Readback.Options
meta import Silmaril.Logic.Lem.Directives.Readback.Options
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Read original fields from the existing two-kernel structural replay. -/

open Silmaril.Logic.Lem Directives.Readback Standard.VerifiedTargets.Emitted

public def main (args : List String) : IO Unit := do
  let [target, root, path] := args | throw (IO.userError "expected TARGET ROOT FIELDS")
  let t ← match target with
    | "hol" => pure Surface.Target.hol
    | "isabelle" => pure .isabelle
    | _ => throw (IO.userError "unknown target")
  let ss ← ["bool", "basic_classes", "function", "maybe"].mapM fun stem => do
    let name := "library/" ++ stem ++ ".lem"
    return (name, ← IO.FS.readFile (System.FilePath.mk root / name))
  let rows := (← IO.FS.lines path).toList.map (·.splitOn " ")
  let [xs] := rows.filter (·[3]? == some "maybe_3") | throw (IO.userError "expected one maybe_3")
  match Standard.linkSources t ss (some Tests.Numbers.predicates) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok d =>
    let some L := Options.inputs? d | throw (IO.userError "missing option layout or equality")
    let some c := Maybe.check? d L xs | throw (IO.userError "source sites or native expression did not match")
    let lines := [c.carrier.site, c.present.val.printer.site, c.cases.val.printer.site].map (·.decl.span.start.line)
    unless lines == (if t == .hol then [19,24,91] else [20,26,90]) do
      throw (IO.userError s!"unexpected Maybe locations {lines}")
    let unused := if t == .hol then xs.idxOf "true" + 1 else xs.idxOf "true"
    unless xs[unused]? == some "true" && (Maybe.check? d L (xs.set unused "false")).isNone do
      throw (IO.userError "changed the discarded default")
    IO.println s!"{target} maybe_3 matches the original sites at {lines}. Changed default rejected."
