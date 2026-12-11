module

import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Collections.Thms
import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
meta import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Lean.Data.Json

/-! Inspect joint links without evaluating any mathematical primitive or claim. -/

open Silmaril.Logic.Lem CrossTarget
open Lean (Json toJson)

private def summary {t ss} : Elaboration.Check (Standard.Linked t ss) → Json
  | .error e => .mkObj [("error", toJson (toString e))]
  | .ok d =>
    let root := d.source.inputs.head?
    let name := root.bind Elaboration.moduleName
    let obligations := d.development.obligations
    let claims := d.development.claims
    let rootOpen := obligations.filter fun c => c.concrete?.isNone && c.key.head? == name
    .mkObj [("rootDecls", toJson (root.map fun f => f.decls.length)),
      ("rootClosed", toJson (claims.countP fun c => c.key.head? == name)),
      ("rootOpen", toJson (rootOpen.map (·.key))),
      ("jobs", toJson (jobs d).length), ("closed", toJson claims.length),
      ("open", toJson (obligations.length - claims.length)),
      ("typeOnly", toJson ((d.development.exports.unavailable.map Prod.fst).eraseDups)),
      ("qualified", toJson ((qualifications d).map Prod.fst).eraseDups.length)]

private theorem checking_eq (ss : Elaboration.Sources) :
    linkSources ss (profile := Tests.Standard.mathematical) =
      linkSources ss (profile := Standard.mathematical) := by
  rw [funext Tests.Standard.mathematical_eq]

private def checkedPowers {ss} (d : Linked ss) : List Elaboration.Key :=
  d.inactive.filterMap fun (path, decl) => do
    let .value (.plain _ b) := decl.val | none
    let (x, rhs) ← Elaboration.bindingRhs b
    let k := path ++ [x.val]
    let some p := otherPair? d.hol d.isa k decl.span rhs | none
    guard ((p.val.1.power? (.inl rfl)).isSome && (p.val.2.power? (.inr rfl)).isSome)
    return k

-- These closures have no one-sided claims. Walk the original declarations,
-- not just the closed assertions. Never accept first-match shadowing.
private def agreement {ss} (d : Linked ss) (eq : (world d.hol).types = (world d.isa).types) : Json := Id.run do
  let names := d.hol.source.inputs.filterMap Elaboration.moduleName
  unless names.head?.any (["Bool", "Basic_classes", "Function", "Tuple", "Maybe", "Maybe_extra"].contains ·) do
    return .null
  let src := (declarations d.hol.source.inputs).filterMap fun (path, x) => match x.val with
    | .claim k ts n _ =>
      let ts := Elaboration.claimTargets k ts
      if Elaboration.selected .hol ts && Elaboration.selected .isabelle ts then some (path ++ [n.val]) else none
    | _ => none
  let h := d.hol.development.obligations.map (·.key)
  let i := d.isa.development.obligations.map (·.key)
  unless decide src.Nodup && src.length == h.length && src.length == i.length &&
      src.all (fun k => h.contains k && i.contains k) do
    return .mkObj [("error", toJson "claim labels do not uniquely cover both selections")]
  let mut pairs := Compound.basis d eq ++ Compound.variants d eq
  let mut definitions := #[]
  let chosen := [["Basic_classes", "pairGreater"], ["Basic_classes", "pairGreaterEq"], ["Maybe", "maybeEqual"]]
  for key in chosen do
    if key.head?.any names.contains then
      match Compound.checkFinal d eq pairs key 2 with
      | .error e => return .mkObj [("error", toJson (toString e))]
      | .ok r =>
        pairs := r.pair :: pairs
        definitions := definitions.push (r.shared.key, r.hol.1.decl.span.start.line, r.isa.1.decl.span.start.line)
  let claims := src.map fun k =>
    let passes := [0, 1, 2].find? fun p => (Compound.named? d eq pairs k p).isSome
    (k, passes)
  return .mkObj [("definitions", toJson definitions), ("claims", toJson claims)]

-- Require a genuine mathematical link. Use the equal executable
-- profile for the carrier check so Lean can compile the driver.
private def report {ss} (d : Linked ss)
    (ok : linkSources ss (profile := Standard.mathematical) = .ok d) : Json :=
  let types := d.typesEq? ((checking_eq ss).trans ok)
    (by simp only [Tests.Standard.mathematical_eq]; rfl)
  let keys := ["id", "comb", "flip", "curry"].map fun n => ["Function", n]
  let chain := types.bind fun h => d.agreement? h.down keys
  let others := d.inactive.filterMap fun (path, decl) => match decl.val with
    | .value (.plain _ b) => (Elaboration.bindingRhs b).map fun (x, _) => path ++ [x.val]
    | _ => none
  .mkObj [("sameTypes", toJson types.isSome), ("functionChain", toJson chain.isSome),
    ("agreement", (types.map fun h => agreement d h.down).getD .null),
    ("manual", toJson (decide (Preceded [] (rows d.hol d.isa)))),
    ("rechecked", toJson others),
    ("powerImplementations", toJson (checkedPowers d)),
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
      have ran := (linkSources_iff d (profile := Tests.Standard.mathematical)).mpr ⟨h, i⟩
      out.mergeObj (report d ((checking_eq ss).symm.trans ran))
  | _, _ => out

public def main (args : List String) : IO Unit := do
  let [dir, manifest] := args | throw (IO.userError "expected repository and closure manifest")
  let input ← IO.FS.readFile manifest
  let batches : List (List String) ← IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  for files in batches do
    let ss ← files.mapM fun (path : String) => do return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
    IO.println (check ss).compress
    (← IO.getStdout).flush
