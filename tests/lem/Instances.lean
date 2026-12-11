module

public import Lean.Data.Json
public import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Replay pinned unsigned functions, a class method and an imported inline. -/

open Silmaril.Logic.Lem Elaboration

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a samples file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let cases : List Sources ← IO.ofExcept (Lean.fromJson? json)
  let good :: bad := cases | throw (IO.userError "missing positive case")
  let keys := ["f", "test8", "test9", "test35"].map (["Helpers", ·]) ++
    ["hold", "localFn", "forward"].map (["Client", ·])
  for target in [Surface.Target.hol, .isabelle] do
    match Standard.linkSources target good with
    | .error e => throw (IO.userError (toString e))
    | .ok d =>
      let arities := keys.map fun k => (d.development.world.lookup k).map (·.1.arity)
      unless arities == [1, 1, 2, 1, 2, 1, 2].map some do
        throw (IO.userError s!"unexpected arities {repr arities}")
      IO.println (Lean.toJson (d.development.claims.map fun c => (c.key, c.run))).compress
    for ss in bad do
      match Standard.linkSources target ss with
      | .ok _ => throw (IO.userError "accepted ill-typed client")
      | .error e =>
        unless e.span.start.file == "client.lem" do throw (IO.userError (toString e))
