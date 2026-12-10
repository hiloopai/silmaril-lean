module

import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Lean.Data.Json

/-! Inspect joint links without evaluating any mathematical primitive or claim. -/

open Silmaril.Logic.Lem CrossTarget
open Lean (Json toJson)

private def summary {t ss} : Elaboration.Check (Standard.Linked t ss) → Json
  | .error e => .mkObj [("error", toJson (toString e))]
  | .ok d =>
    let closed := d.development.claims.length
    .mkObj [("jobs", toJson (jobs d).length), ("closed", toJson closed),
      ("open", toJson (d.development.obligations.length - closed)),
      ("typeOnly", toJson ((d.development.exports.unavailable.map Prod.fst).eraseDups)),
      ("qualified", toJson ((qualifications d).map Prod.fst).eraseDups.length)]

private theorem checking_eq (ss : Elaboration.Sources) :
    linkSources ss (profile := Tests.Standard.mathematical) =
      linkSources ss (profile := Standard.mathematical) := by
  rw [funext Tests.Standard.mathematical_eq]

private def report {ss} (d : Linked ss)
    (ok : linkSources ss (profile := Tests.Standard.mathematical) = .ok d) : Json :=
  let types := d.typesEq? ok
  let keys := ["id", "comb", "flip", "curry"].map fun n => ["Function", n]
  let chain := types.bind fun h => d.agreement? h.down keys
  .mkObj [("sameTypes", toJson types.isSome), ("functionChain", toJson chain.isSome),
    ("uniformCollections", toJson ((Library.Collections.catalog.filter d.uniformCollection).map (·.slot.key)))]

private def check (ss : Elaboration.Sources) : Json :=
  let hol := Standard.linkSources .hol ss (profile := Tests.Standard.mathematical .hol)
  let isa := Standard.linkSources .isabelle ss (profile := Tests.Standard.mathematical .isabelle)
  let out := Json.mkObj [("sources", toJson (ss.map Prod.fst)), ("hol", summary hol), ("isa", summary isa)]
  match h : hol, i : isa with
  | .ok l, .ok r =>
    match compare l r with
    | .error e => out.mergeObj (.mkObj [("comparisonError", toJson (toString e))])
    | .ok c =>
      let d := Linked.mk l r c.down
      out.mergeObj (report d ((linkSources_iff d (profile := Tests.Standard.mathematical)).mpr ⟨h, i⟩))
  | _, _ => out

public def main (args : List String) : IO Unit := do
  let [dir, manifest] := args | throw (IO.userError "expected repository and closure manifest")
  let input ← IO.FS.readFile manifest
  let batches : List (List String) ← IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  for files in batches do
    let ss ← files.mapM fun (path : String) => do return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
    IO.println (check ss).compress
    (← IO.getStdout).flush
