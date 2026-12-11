module

import Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
meta import Silmaril.Logic.Lem.Directives.Readback.Provenance.Maybe
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

/-! Read original fields from the existing two-kernel structural replay. -/

open Silmaril.Logic.Lem Directives.Readback Standard.VerifiedTargets.Emitted

public def main (args : List String) : IO Unit := do
  let [target, root, path, sigPath] := args | throw (IO.userError "expected TARGET ROOT FIELDS SIGNATURE")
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

    let block := rows.drop 31
    let probes := (← IO.FS.lines sigPath).toList.map (·.splitOn " ")
    let some batch := Provenance.Maybe.check? d L probes block
      | throw (IO.userError "Maybe sites, signature or claims disagree")
    let owned := (Provenance.Maybe.owned d).map (·.decl.span.start.line)
    unless owned == (if t == .hol then [19,24,29,91,108,121,162,185] else [20,26,31,90,164,183]) &&
        batch.batch.consumers.length == 23 do
      throw (IO.userError "incomplete Maybe batch")
    for forged in [block.drop 1, block.reverse, block.modify 0 (·.set 18 "Other"),
        block.modify 0 (·.set 2 "Other")] do
      unless (Provenance.Maybe.check? d L probes forged).isNone do
        throw (IO.userError "accepted an incomplete, reordered or shadowed batch")
    unless (Provenance.Maybe.check? d L (probes.modify 1 (·.set 4 "Other")) block).isNone do
      throw (IO.userError "accepted a signature from another theory")
    let refs := Provenance.uses (Options.reader d L) batch.batch.consumers
    IO.println s!"{target} checked sites {owned} against 23 assertions and {refs.length} native constant occurrences."
