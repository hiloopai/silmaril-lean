module

import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Thms
import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
meta import Silmaril.Logic.Lem.CrossTarget.Compound.Variants
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Surface.Lexer.Defs
meta import Silmaril.Logic.Lem.Surface.Lexer.Defs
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

private def sharedLabels (fs : List Surface.File) : List Elaboration.Key :=
  (declarations fs).filterMap fun (path, x) => match x.val with
    | .claim k ts n _ =>
      let ts := Elaboration.claimTargets k ts
      if Elaboration.selected .hol ts && Elaboration.selected .isabelle ts then some (path ++ [n.val]) else none
    | _ => none

-- Named.atSource uses uniqueness in the whole development. Restrict
-- only the coverage check to the root when its imports have other labels.
private def covers (src h i : List Elaboration.Key) (inScope : Elaboration.Key → Bool := fun _ => true) : Bool :=
  decide (src.Nodup ∧ h.Nodup ∧ i.Nodup) &&
    src.length == h.countP inScope && src.length == i.countP inScope &&
    src.all (fun k => inScope k && h.contains k && i.contains k)

example : covers [["A"]] [["A"], ["B"]] [["A"]] (· == ["A"]) := by decide +kernel
example : covers [["A"]] [["A"], ["B"], ["B"]] [["A"]] (· == ["A"]) = false := by decide +kernel

-- These closures have no one-sided claims. Walk the original declarations,
-- not just the closed assertions. Never accept first-match shadowing.
private def agreement {ss} (d : Linked ss) (eq : (world d.hol).types = (world d.isa).types) : Json := Id.run do
  let names := d.hol.source.inputs.filterMap Elaboration.moduleName
  unless names.head?.any (["Bool", "Basic_classes", "Function", "Tuple", "Maybe", "Maybe_extra"].contains ·) do
    return .null
  let src := sharedLabels d.hol.source.inputs
  let h := d.hol.development.obligations.map (·.key)
  let i := d.isa.development.obligations.map (·.key)
  unless covers src h i do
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

-- Compare the original root obligations, including those with free
-- parameters. A missing comparison is inconclusive. Do not evaluate
-- the mathematical dictionaries or foreign implementations.
private def libraryAgreement {ss} (d : Linked ss)
    (ok : linkSources ss (profile := Standard.mathematical) = .ok d) : Json := Id.run do
  let some file := d.hol.source.inputs.head? | return .null
  let some name := Elaboration.moduleName file | return .null
  unless ["Num", "Set", "Map"].contains name do return .null
  let some (path, text) := ss.head? | return .null
  let .ok tokens := Surface.Lexer.tokenize path text | return .null
  let values := (tokens.toList.filterMap fun x => match x.kind with
      | .literal (.num _ n) => some n
      | _ => none).eraseDups
  let labels := sharedLabels [file]
  let inRoot (k : Elaboration.Key) := k.head? == some name
  let l := d.hol.development.obligations.map (·.key)
  let r := d.isa.development.obligations.map (·.key)
  unless covers labels l r inRoot do return .mkObj [("error", toJson "missing root or nonunique claim labels")]
  if ls : d.hol.prepared.layouts.isEmpty && d.isa.prepared.layouts.isEmpty then
    have layouts : d.hol.prepared.layouts = d.isa.prepared.layouts := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at ls
      exact ls.1.trans ls.2.symm
    if on : d.hol.prepared.reals?.isSome = d.isa.prepared.reals?.isSome then
      let ty := d.types_eq ok layouts
      let carriers := (d.preparation ok layouts).1
      let nk := Library.Scalar.externals.map (·.key) ++ d.hol.prepared.numbers.operations.map (·.key)
      let nums := nk.eraseDups.filterMap fun k =>
        (Compound.number? d.hol d.isa carriers on k).map fun x => (k, x.val)
      let coll := Library.Collections.catalog.filterMap fun o =>
        (Compound.collection? d ok layouts o).map fun x => (o.slot.key, x.val)
      let eq := (Compound.structural? d.hol d.isa).toList.map Subtype.val
      let literals := values.map fun n => Compound.scalar d.hol d.isa carriers (.numeral n)
      let prim := Library.Scalar.externals.map fun e => Compound.scalar d.hol d.isa carriers (.external e)
      let pairs := Compound.basis d ty values ++ literals ++ prim ++ eq ++ Compound.variants d ty ++
        nums.map Prod.snd ++ coll.map Prod.snd
      let keep := nums.map Prod.fst ++ coll.map Prod.fst
      let claims := labels.map fun k =>
        (k, [0, 1, 2, 3].find? fun n => (Compound.named? d ty pairs k n keep).isSome)
      return .mkObj [("numbers", toJson (nums.map Prod.fst)), ("collections", toJson (coll.map Prod.fst)),
        ("claims", toJson claims)]
    else return .mkObj [("error", toJson "incompatible real catalogues")]
  else return .mkObj [("error", toJson "expected empty witness layouts")]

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
    ("libraryAgreement", libraryAgreement d ok),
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
