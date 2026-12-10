module

import Lean.Data.Json
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs

/-! Import actual library declarations, then check a separately parsed client. -/

open Silmaril.Logic.Lem Core Elaboration Library
open Lean (Json toJson)

private abbrev carriers := Scalar.types TypeModel.unit

private def probes {t inputs} (b : DevelopmentWith (Library.Adapter.rules t .unit) carriers inputs)
    (samples : List (Nat × Nat)) : Check Json := do
  if samples.isEmpty then return Json.mkObj []
  let read (x : String) (a : Ty 0) : Check (@Val 0 carriers Fin.elim0 a) := do
    let name : Surface.Path := ⟨⟨default, "Consumer"⟩, [⟨default, x⟩]⟩
    let u ← b.exported name a
    return @Term.value _ carriers _ _ (b.world.runtimeAt b.files.extension.types_eq) u.term Fin.elim0
  let bytes : List UInt8 ← read "bytes" Scalar.string
  let sizes : List Nat ← read "sizes" (.list .nat)
  let results ← ["nat", "natural", "int", "integer"].mapM fun k => do
    let f : Nat → Nat → List Bool ← read ("probe" ++ k) (.arr Scalar.numeral (.arr Scalar.numeral (.list .bool)))
    return (k, toJson (samples.map fun (x, y) => f x y))
  return Json.mkObj ([("bytes", toJson (bytes.map UInt8.toNat)), ("sizes", toJson sizes)] ++ results)

private def replay (target : Surface.Target) (src : Sources) (client : String)
    (samples : List (Nat × Nat)) : Check Json :=
  let hooks := Library.Adapter.standard target .unit
  (linkSourcesWith (Library.Adapter.rules target .unit) carriers hooks src).bind fun imports =>
  (parseSources [("consumer.lem", client)]).bind fun files =>
  (linkAfter hooks imports.development files).bind fun b => do
    let claims := b.claims.map fun c => (c.key, c.run)
    let mut keys := []
    let mut sites := []
    for job in imports.development.files.jobs do
      if let .install s _ p := job then
        keys := keys ++ p.values.map s.key
        sites := sites ++ p.metadata.map s.key
    let results ← probes b samples
    return Json.mkObj [("claims", toJson claims), ("keys", toJson keys),
      ("metadata", toJson sites), ("probes", results)]

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a sample file")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases : List (Sources × String × List (Nat × Nat)) ← IO.ofExcept (Lean.fromJson? json)
  for (sources, client, samples) in cases do
    for target in [Surface.Target.hol, .isabelle] do
      let r ← IO.ofExcept ((replay target sources client samples).mapError toString)
      IO.println r.compress
