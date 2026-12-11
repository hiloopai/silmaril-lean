module

public import Silmaril.Logic.Lem.CrossTarget.Tests
meta import Silmaril.Logic.Lem.CrossTarget.Tests
import Silmaril.Logic.Lem.CrossTarget.Agreement.Check
meta import Silmaril.Logic.Lem.CrossTarget.Agreement.Check
import Silmaril.Logic.Lem.CrossTarget.Private.Tests
meta import Silmaril.Logic.Lem.CrossTarget.Private.Tests
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
public import Lean.Data.Json

open Silmaril.Logic.Lem.CrossTarget

open Silmaril.Logic.Lem in
/-- Inspect the links and rigid source trees without evaluating a logical predicate. -/
private def checkLibrary (ss : Elaboration.Sources) (manual : Bool) : IO (List Elaboration.Key) := do
  match linkSources ss manual (some Tests.Numbers.predicates) with
  | .error e => throw (IO.userError (toString e))
  | .ok d =>
    let claims := observations d.hol
    let blocked := (d.hol.development.exports.unavailable.map Prod.fst).eraseDups
    let known := ((qualifications d.hol).map Prod.fst).eraseDups
    unless claims == observations d.isa && claims.length == 31 && claims.all Prod.snd &&
        blocked.length == 6 && known.length == 28 && blocked.all (fun k => !(d.require k).isOk) do
      throw (IO.userError "unexpected Basic_classes claims, signatures or unavailability")
    let keys := ["id", "comb", "flip", "curry"].map (fun n => ["Function", n])
    let some chain := Elaboration.Scheduling.Isolation.shared? .initial (jobs d.hol)
      (world d.hol) (world d.isa) keys 512 | throw (IO.userError "cannot compare Function bodies")
    for key in keys do
      unless (chain.val.lookup key).isSome && (d.require key).isOk do
        throw (IO.userError s!"missing shared Function key {key}")
    return claims.map Prod.fst

/-- Read the entire pinned file unchanged. Check the secondary spelling
and retain an out-of-profile inline, separate from the ordinary body. -/
public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the pinned library directory")
  let text ← IO.FS.readFile (dir ++ "/bool.lem")
  let ss := [("bool.lem", text)]
  match linkSources ss true with
  | .error e => throw (IO.userError (toString e))
  | .ok d =>
    let hv := observations d.hol
    unless hv == observations d.isa && hv.length == 22 && hv.all Prod.snd do
      throw (IO.userError "expected the same 22 true Bool claims on each target")
    unless ((d.require ["Bool", "imp"]).toOption.map Shared.key) == some ["Bool", "-->"] do
      throw (IO.userError "incorrect Bool.imp owner")
    unless d.inactive.any (fun (_, x) => x.val matches .value (.inline ..)) do
      throw (IO.userError "lost the unselected inline declaration")
    let basic ← IO.FS.readFile (dir ++ "/basic_classes.lem")
    let funcs ← IO.FS.readFile (dir ++ "/function.lem")
    let library := ss ++ [("basic_classes.lem", basic), ("function.lem", funcs)]
    let labels ← checkLibrary library false
    unless (← checkLibrary library true) == labels do
      throw (IO.userError "the manual check changed the claim labels")
    let orders := Private.Tests.History.orders.map fun batch => (batch, "")
    IO.println (Lean.toJson (Tests.cases ++ orders ++ [(ss, ""), (library, "")], labels)).compress
