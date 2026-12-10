module

import Lean.Data.Json
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Replay supplied original sources and read client exports as bytes -/

open Silmaril.Logic.Lem
open Lean (Json toJson)

private def bytes {t ss} (d : Standard.Linked t ss) (name : String) : Elaboration.Check (List Nat) := do
  let u ← d.development.exported ⟨⟨default, "Probe"⟩, [⟨default, name⟩]⟩ Library.Scalar.string
  let h := d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm
  let s : List UInt8 := @Core.Term.value _ (Library.Scalar.types d.prepared.types) _ _
    (d.development.world.runtimeAt h) u.term Fin.elim0
  return s.map UInt8.toNat

private def report (ss : Elaboration.Sources) (t : Surface.Target) (names : List String) : Json :=
  match Standard.linkSources t ss with
  | .error e => Json.mkObj [("error", toJson (toString e))]
  | .ok d =>
    let failed := d.development.claims.filter fun q => !q.run
    let probe := d.development.claims.filter fun q => q.key.head? == some "Probe"
    Json.mkObj [("claims", toJson d.development.claims.length), ("failed", toJson (failed.map (·.key))),
      ("probe", toJson (probe.map (·.key))),
      ("sites", toJson d.foreignSites.length), ("bytes", toJson (names.map fun n => (bytes d n).toOption)),
      ("unavailable", toJson (d.development.exports.unavailable.map Prod.fst))]

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected batch JSON file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let cases : List (String × Elaboration.Sources × List String) ← IO.ofExcept (Lean.fromJson? json)
  for (name, ss, exports) in cases do
    IO.println (Json.mkObj [("case", toJson name), ("hol", report ss .hol exports),
      ("isabelle", report ss .isabelle exports)]).compress
