module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Thms
import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

open Silmaril.Logic.Lem Standard VerifiedTargets.Emitted Core

private def inspect {t ss} (d : Linked t ss)
    (order : ClaimTable d.development.world Order.fragment)
    (opts : ClaimTable d.development.world Options.fragment)
    (k : Elaboration.Key) (xs : Fields) : Option Bool :=
  if h : (d.development.claim? k).isSome then
    let q := Shallow.namedClaim d.development k h
    match k with
    | ["Bool", _] => (Boolean.result? d q xs).map Subtype.val
    | ["Basic_classes", _] => (order.result? q xs).map Subtype.val
    | ["Maybe", _] => (opts.result? q xs).map Subtype.val
    | _ => none
  else none

public def main (args : List String) : IO Unit := do
  let [target, root, path] := args | throw (IO.userError "expected TARGET ROOT READBACK")
  let t ← match target with
    | "hol" => pure Surface.Target.hol
    | "isabelle" => pure .isabelle
    | _ => throw (IO.userError "unknown profile")
  let names : List String := ["library/bool.lem", "library/basic_classes.lem", "library/function.lem", "library/maybe.lem"]
  let inputs ← names.mapM fun name => do
    return (name, ← IO.FS.readFile (System.FilePath.mk root / System.FilePath.mk name))
  let lines ← IO.FS.lines path
  match Standard.linkSources t inputs (some Tests.Numbers.predicates) with
  | .error e => throw (IO.userError (reprStr e))
  | .ok d =>
    let rows := lines.toList.map (·.splitOn " ")
    let labels := d.development.claims.map (fun q => q.key.getLast?)
    unless rows.length == 54 && rows.map (·[3]?) == labels do
      throw (IO.userError "unexpected assertion order")
    let some order := Order.reader? d | throw (IO.userError "ordering layout missing")
    let some opts := Options.reader? d | throw (IO.userError "option or equality import missing")
    let check := inspect d order opts
    for (q, xs) in d.development.claims.zip rows do
      unless check q.key xs == some true do throw (IO.userError s!"failed to validate {xs[3]!}")
      -- All the original claims hold. Bare truth does not reconstruct any of them.
      unless (check q.key (xs.take 5 ++ ["true"])).isNone do throw (IO.userError "accepted a different proposition")
    let xor := rows[18]!
    let reversed := xor.take (xor.length - 2) ++ ["false", "true"]
    unless (check ["Bool", "xor_1"] reversed).isNone do throw (IO.userError "accepted reversed xor operands")
    let gt := rows[25]!
    let different := gt.set (gt.idxOf "true" + 1) "false"
    unless (check ["Basic_classes", "ordering_match_1"] different).isNone do
      throw (IO.userError "accepted a changed wildcard branch")
    let mb := rows[37]!
    -- The default is discarded on Just. Changing it preserves the answer.
    let wrong := if t == .hol then mb.idxOf "true" + 1 else mb.idxOf "true"
    unless mb[wrong]? == some "true" && (check ["Maybe", "maybe_3"] (mb.set wrong "false")).isNone do
      throw (IO.userError "accepted a changed option default")
    IO.println s!"{target}: checked 54/54 linked assertions against kernel readbacks and rejected changed terms"
