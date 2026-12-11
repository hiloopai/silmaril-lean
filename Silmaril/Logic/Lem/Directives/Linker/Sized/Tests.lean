module

import Silmaril.Logic.Lem.Directives.Linker.Sized.Runtime
import all Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
import Silmaril.Logic.Lem.Numeric.Source.Whole.Read
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Numeric.Shallow.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Lean.Util.CollectAxioms

/-! # Original size-polymorphic representations in both linked histories -/

namespace Silmaril.Logic.Lem.Directives.Linker.Sized.Tests
open Numeric
open scoped Shallow
set_option maxRecDepth 24000

private def sample := lem_files% ["sizes.lem" => "val f : forall ''n. vector bool ''n -> bool
declare hol target_rep function f v = true
declare isabelle target_rep function f v = true
assert p : f [|true|]"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def link (isa : Bool) := sample.standard (target isa) (by cases isa <;> lem_rfl)

private theorem joint :
    (CrossTarget.Spine.checkStrict (.standard (link false)) (.standard (link true))).isOk := by lem_rfl

private def sites (isa : Bool) := (link isa).development.files.jobs.filterMap fun job =>
  match job with
  | .install s ⟨l, .directive (.termRep dst .function path xs (.replacement e))⟩ p =>
    some (l.start.line, s.path, dst, Elaboration.components path, xs.map (·.val), e.val, p.families)
  | _ => none

private theorem selected (isa : Bool) :
    sites isa = [(if isa then 3 else 2, ["Sizes"], target isa, ["f"], ["v"], .lit (.bool true), ["f"])] := by
  cases isa <;> lem_rfl

open Numeric.Source.Whole in
private theorem whole (isa : Bool) :
    let d := link isa
    ∃ x : Reconstruction.Whole.BatchTree _ (target isa) d.source.inputs (Reconstruction.eraseBuild d.development),
      x.Matches (Clients.alignment d.prepared (alignment d.prepared).install) :=
  let a := (link isa).prepared
  (Clients.reader a ((reader a).atTypes a.types).install 16).covers (link isa).development rfl rfl
    (by cases isa <;> lem_rfl)

private abbrev arg : Ty 0 1 := .vector .bool (.var 0)
private abbrev profile : FamilyProfile := ⟨0, 1, [], .arr arg .bool⟩

private def f (isa : Bool) := (Shallow.family? (link isa).development ["Sizes","f"] profile).get
  (by cases isa <;> lem_rfl)

private theorem hd (isa : Bool) : (link isa).development.world.types = Vector.types (link isa).prepared.types :=
  (link isa).development.files.extension.types_eq.trans (link isa).prepared.vectors.symm

-- Identify the actual issued table, then use its transport law to
-- compute in vector carriers, without reducing proof-dependent casts.
private def body (F : Core.Fragment) : profile.scheme.Body F :=
  .lam (.convert (.leaf (a := .bool) fun _ _ => .bool true) (fun _ _ => rfl))

private abbrev initial {t} (p : Standard.Prepared t) := Elaboration.World.start p.rules p.types
private def vec {t} (p : Standard.Prepared t) :=
  (Adapter.operations {p.numericPart with primitives := p.vectors.symm ▸ p.numericPart.primitives}
    (w := initial p) rfl p.vectors.symm).vec

private def expanded {t} (p : Standard.Prepared t) :=
  (initial p).install (Adapter.batch p.vectors.symm ((initial p).dataIncludes rfl p.vectors.symm) (vec p)
    profile.scheme (body _) ["Sizes", "f"])

private theorem world_eq (isa : Bool) :
    (link isa).development.world = expanded (link isa).prepared := by cases isa <;> lem_rfl

private def table {t} (p : Standard.Prepared t) : @Core.Model (Vector.types p.types) (expanded p).frag :=
  letI := Vector.types p.types
  let M := (initial p).runtimeAt p.vectors.symm
  M.sum (Adapter.meaning M profile.scheme (body _))

private theorem models {t} (p : Standard.Prepared t) {z : Elaboration.World} (same : z = expanded p)
    (h : z.types = Vector.types p.types) :
    z.runtimeAt h = Eq.ndrec (motive := fun w => @Core.Model (Vector.types p.types) w.frag) (table p) same.symm := by
  subst z
  exact Adapter.batch_runtime p.vectors.symm ((initial p).dataIncludes rfl _) (vec p)
    profile.scheme (body _) ["Sizes", "f"]

private theorem observed (isa : Bool) : CrossTarget.observations (link isa) = [(["Sizes","p"],true)] := by
  unfold CrossTarget.observations
  simp only [Elaboration.Claim.run_at _ (hd isa), models _ (world_eq isa) (hd isa)]
  cases isa <;> lem_rfl

private theorem constant (isa : Bool) :
    (f isa).atModel (hd isa) = fun _ _ _ _ => true := by
  rw [Shallow.FamilyValue.atModel, models _ (world_eq isa) (hd isa)]
  cases isa <;> lem_rfl

-- Clients can use the original trees after an arbitrary continuation.
example {t dst T w s path xs e x} {v z : Elaboration.World}
    (a : Definition t dst T w v.frame s path xs e x) (tail : Elaboration.Extension v z) :
    (a.later tail).Computes a.trees w.runtime z.runtime :=
  (a.later tail).computes

-- Entailment here is in the linked reference contract.
private theorem targets (isa : Bool) :
    let d := link isa
    ∃ p, Development.named d.development ["Sizes","p"] = some p ∧
      (Development.plain.room d.signature).Entails ∅ p ∧
      (∀ V, ((Development.hol4 V).I.obj d.signature).Entails ∅ (HOL4.FromLem.Family.sentence V p)) ∧
      (Development.isabelle.I.obj d.signature).Entails ∅ (ToIsabelle.translate p) := by
  obtain ⟨p, h, a, b, c⟩ := (link isa).named_targets (key := ["Sizes","p"]) (b := true)
    (by change (CrossTarget.observations _).lookup _ = _; rw [observed]; rfl)
  exact ⟨p, h, a.mpr rfl, fun V => (b V).mpr rfl, c.mpr rfl⟩

private def unary := "val f : forall ''n. vector bool ''n -> bool"
private def positive := "val f : forall ''n. ''n >= 1 => vector bool ''n -> bool"

private def both (s rhs : String) (use := "assert p : f [|true|]") (other := rhs) : Elaboration.Sources :=
  [("sample.lem", s ++ "\ndeclare hol target_rep function " ++ rhs ++
    "\ndeclare isabelle target_rep function " ++ other ++ "\n" ++ use)]

-- A present Boolean is the expected observation of p. Absence requires
-- rejection by that selection. Strict checking also types excluded RHSs.
private structure Case where
  files : Elaboration.Sources
  hol : Option Bool := some true
  isa : Option Bool := hol
  strict : Bool := hol.isSome && isa.isSome
  stock : Bool := strict
  selected : Bool := stock

private def examples : List Case := [
  {files := sample.val.map fun x => (x.filename, x.source)},
  {files := both unary "f v = true" (other := "f v = false"), isa := some false},
  {files := both ("type token = | X " ++ positive) "f X = X.[0]"
    "declare coq target_rep function f X = X.[0] assert p : f [|true|]"},
  {files := both "val f : forall 'a ''n. ''n >= 1 => vector 'a ''n -> 'a" "f v = v.[0]"},
  {files := both positive "f v = v.[0]" "assert p : f [|false;true|]", hol := some false},
  {files := both "val f : forall ''n ''m. ''m >= 1 => vector bool ''n -> vector bool ''m -> bool"
    "f left right = right.[0]" "assert p : f [|false;false|] [|true|]"},
  {files := both unary "f = fun v -> true"},
  {files := both (unary ++ " -> bool") "f v = fun x -> x" "assert p : f [|true|] false", hol := some false},
  {files := both "val f [`keep`] : forall ''n. vector bool ''n -> bool" "keep v = true"},
  {files := both unary "f v = v", hol := none},
  {files := both unary "f v y = true", hol := none},
  {files := both (unary ++ " -> bool") "f v v = true" "assert p : f [|true|] false", hol := none},
  {files := both unary "f v = f v", hol := none, stock := true, selected := false},
  {files := both "val f : forall ''n. ''n >= 2 => vector bool ''n -> bool" "f v = v.[0]", hol := none},
  {files := both unary "f v = true" "declare hol target_rep function f v = true assert p : f [|true|]",
    hol := none, isa := some true},
  {files := both unary "f v = true" (other := "f v = v"), isa := none},
  {files := both ("type token = | X " ++ unary) "f X = true"
    "declare coq target_rep function f X = X assert p : f [|true|]", strict := false},
  -- Stock accepts these texts. Our total equations need a safe index
  -- at every admitted width, an inhabited range and a pure operand.
  {files := both unary "f v = v.[0]", hol := none, stock := true},
  {files := both positive "f v = v.[1]", hol := none, stock := true},
  {files := both "val f : forall ''n. ''n >= 1, ''n = 0 => vector bool ''n -> bool" "f v = true"
    "assert p : true", hol := none, stock := true},
  {files := both unary "f v = `unknown`", hol := none, stock := true}]

/-- Replay the identical bytes under the pin with no selection, each
prover separately and both together. -/
public def cases : List (List (String × String) × List Bool) :=
  examples.map fun e => (e.files, [e.stock, e.selected, e.selected, e.selected])

private def checkCase (e : Case) : Bool :=
  let h := Standard.linkSources .hol e.files
  let i := Standard.linkSources .isabelle e.files
  let check := fun {t : Surface.Target} (a : Option (Standard.Linked t e.files)) (b : Option Bool) =>
    a.map (fun d => (CrossTarget.observations d).map fun (k, r) => (k.getLastD "", r)) ==
      b.map (fun r => [("p", r)])
  check h.toOption e.hol && check i.toOption e.isa &&
    match h, i with
    | .ok a, .ok b => (CrossTarget.Spine.checkStrict (.standard a) (.standard b)).isOk == e.strict
    | _, _ => !e.strict

#guard (examples.filter (!checkCase ·)).map (·.files) == []

run_elab do
  for n in [``linked, ``Definition.later, ``Definition.agrees, ``Definition.computes, ``Definition.equations_iff,
      ``Definition.runtime_equations, ``Standard.Linked.replacement_cases, ``Adapter.operationsAt_eq, ``Adapter.adapterUsing_eq,
      ``joint, ``selected, ``whole, ``constant, ``observed, ``targets] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses unexpected axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Sized.Tests
