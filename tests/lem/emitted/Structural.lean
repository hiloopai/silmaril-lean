module

import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Boolean.Thms
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

open Silmaril.Logic.Lem Standard VerifiedTargets.Emitted Core

private def inspect {t ss} (d : Linked t ss) (xs : Fields) : Option Bool :=
  let key := ["Bool", xs[3]?.getD ""]
  if h : (d.development.claim? key).isSome then
    (Boolean.result? d (Shallow.namedClaim d.development key h) xs).map Subtype.val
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
    for xs in rows.take 22 do
      unless inspect d xs == some true do throw (IO.userError s!"failed to validate {xs[3]!}")
      -- All the original claims hold. Bare truth does not reconstruct any of them.
      unless (inspect d (xs.take 5 ++ ["true"])).isNone do throw (IO.userError "accepted a different proposition")
    let xor := rows[18]!
    let reversed := xor.take (xor.length - 2) ++ ["false", "true"]
    unless (inspect d reversed).isNone do throw (IO.userError "accepted reversed xor operands")
    IO.println s!"{target}: checked 22/54 linked assertions against kernel readbacks and rejected changed terms"
