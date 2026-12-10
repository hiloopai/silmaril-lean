module

public import Silmaril.Logic.Lem.CrossTarget.Tests
meta import Silmaril.Logic.Lem.CrossTarget.Tests
public import Lean.Data.Json

open Silmaril.Logic.Lem.CrossTarget

/-- Read the entire pinned file unchanged. Check the secondary spelling
and retain an out-of-profile inline, separate from the ordinary body. -/
public def main (args : List String) : IO Unit := do
  let [filename] := args | throw (IO.userError "expected the pinned library/bool.lem")
  let text ← IO.FS.readFile filename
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
    IO.println (Lean.toJson (Tests.cases ++ [(ss, "")])).compress
