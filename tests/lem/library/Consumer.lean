module

import Lean.Data.Json
import Silmaril.Logic.Lem.Shallow.Defs
meta import Silmaril.Logic.Lem.Shallow.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Import actual library declarations, then check a separately parsed client. -/

open Silmaril.Logic.Lem Core Elaboration Library
open Lean (Json toJson)

private def probes {t ss} (linked : Standard.Linked t ss)
    (samples : List (Nat × Nat)) : Check Json := do
  if samples.isEmpty then return Json.mkObj []
  let read (x : String) (a : Ty 0) : Check (@Val 0 (Scalar.types linked.prepared.types) Fin.elim0 a) := do
    let some v := Shallow.value? linked.development ["Consumer", x] ⟨0, a⟩
      | reject default s!"missing or mistyped Consumer.{x}"
    return cast (congrArg (fun D => @Val 0 D Fin.elim0 a)
      linked.prepared.scalars.eq_types.symm) (v.apply Fin.elim0)
  let bytes : List UInt8 ← read "bytes" Scalar.string
  let sizes : List Nat ← read "sizes" (.list .nat)
  let literals : List Bool ← read "numbers" (.list .bool)
  let results ← ["nat", "natural", "int", "integer"].mapM fun k => do
    let f : Nat → Nat → List Bool ← read ("probe" ++ k) (.arr Scalar.numeral (.arr Scalar.numeral (.list .bool)))
    return (k, toJson (samples.map fun (x, y) => f x y))
  return Json.mkObj ([("bytes", toJson (bytes.map UInt8.toNat)), ("sizes", toJson sizes),
    ("literals", toJson literals)] ++ results)

private def observe {t ss} (linked : Standard.Linked t ss) (samples : List (Nat × Nat)) : Check Json := do
  let b := linked.development
  let claims := b.claims.map fun c => (c.key, c.run)
  let mut keys := []
  let mut sites := []
  let mut replacements := []
  for job in b.files.jobs do
    if let .install s d p := job then
      if (d.val matches .directive (.termRep ..)) && p.confirmsUndefined.isNone && !Standard.foreignSite job then
        replacements := (d.span.start.file, d.span.start.line) :: replacements
      if s.path.head? != some "Consumer" then
        keys := keys ++ p.values.map s.key
        sites := sites ++ p.metadata.map s.key
  let foreign := linked.foreignSites.filterMap fun j =>
    match j with
    | .install _ d _ => some (d.span.start.file, d.span.start.line)
    | _ => none
  let results ← probes linked samples
  return Json.mkObj [("claims", toJson claims), ("keys", toJson keys),
    ("metadata", toJson sites), ("foreignSites", toJson foreign),
    ("typedReplacements", toJson replacements.reverse), ("probes", results)]

-- No client in this replay introduces a new carrier. Compare the observable
-- interface, claims and native applications via both Standard entry points.
private def replay (target : Surface.Target) (src : Sources) (client : String)
    (samples : List (Nat × Nat)) : Check Json :=
  let more := [("consumer.lem", client)]
  (Standard.linkSources target src).bind fun imports =>
  (Standard.linkAfter imports more).bind fun resumed =>
  (Standard.linkSources target (src ++ more)).bind fun whole => do
    let result ← observe resumed samples
    unless result == (← observe whole samples) do
      reject default "incremental and one-shot client results differ"
    return result

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a sample file")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases : List (Sources × String × List (Nat × Nat)) ← IO.ofExcept (Lean.fromJson? json)
  for (sources, client, samples) in cases do
    for target in [Surface.Target.hol, .isabelle] do
      let r ← IO.ofExcept ((replay target sources client samples).mapError toString)
      IO.println r.compress
