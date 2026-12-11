module

import Silmaril.Logic.Lem.Elaboration.Resolve.Phantom.Thms
import all Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Goals
import Silmaril.Logic.Lem.Shallow.Batch
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # One polymorphic projection at unit and bool, then nested and repeated calls -/

namespace Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
open Core Elaboration Reconstruction.Whole Reconstruction.Expression.Read.Combined
open scoped Shallow
set_option maxRecDepth 8192

private def demo := lem_files% [
  "demo.lem" => "let (f,g) = ((fun x -> x),(fun x -> x))
let u = f ()
assert p : f true"]

private def first (isa : Bool) :=
  demo.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

example (isa : Bool) : (reportLinked (first isa)).map JobResult.accepted = [true,true,true] := by
  cases isa <;> lem_rfl

private def files := demo.append (lem_files% [
  "usepair.lem" => "open import Demo
let nested = f (g true)
assert q : f (g true)
assert r : f (f false)"])

private def project (isa : Bool) :=
  files.standard (if isa then .isabelle else .hol) (by cases isa <;> lem_rfl)

private theorem jobs (isa : Bool) :
    (reportLinked (project isa)).map JobResult.accepted = List.replicate 6 true := by
  cases isa <;> lem_rfl

private theorem covered (isa : Bool) : (readLinked? (project isa)).isSome := by
  rw [← reportLinked_all (project isa)]
  exact (List.all_map (f := JobResult.accepted) (p := id)).symm.trans
    (congrArg (fun bs => bs.all id) (jobs isa))

private inductive Label where
  | p | q | r

private def key : Label → Key
  | .p => ["Demo","p"]
  | .q => ["Usepair","q"]
  | .r => ["Usepair","r"]

private def original (isa : Bool) (i : Label) :=
  (Shallow.namedObligation (project isa).development (key i) (by cases isa <;> cases i <;> lem_rfl)).claim

example (isa : Bool) :
    (project isa).development.obligations.map (fun o => (o.key, o.kind, o.body.params, o.body.locals)) =
      [(key .p, .assertion, ["#0"], []), (key .q, .assertion, ["#0","#1"], []),
        (key .r, .assertion, ["#0","#1"], [])] := by cases isa <;> lem_rfl

example (isa : Bool) : (project isa).development.claims = [] := by cases isa <;> lem_rfl
example : (CrossTarget.Spine.checkStrict (.standard (project false)) (.standard (project true))).isOk := by lem_rfl

private def arguments {F n d} : Linked F n d → List (List (Ty n))
  | .global r => [List.ofFn r.args]
  | .app f x => arguments f ++ arguments x
  | _ => []

private abbrev sig : Elaboration.Signature := ⟨["#0","#1"],.bool⟩
private def nested (isa : Bool) :=
  (public? (project isa) ["Usepair","nested"] sig 16).get (by cases isa <;> lem_rfl)

example (isa : Bool) : arguments ((nested isa).value.saved (nested isa).available).erase =
    [[.bool,.param 0],[.param 1,.bool]] := by cases isa <;> lem_rfl

private theorem source (isa : Bool) (δ : TyEnv 2) : denote (nested isa) δ = true := by
  rw [← denotes]
  cases isa <;> lem_rfl

private def hook (isa : Bool) (i : Label) :=
  let w := origin (project isa) (original isa i)
  (project isa).prepared.hooks.runGroup w.world w.rules_eq w.types_eq

private theorem exactBody (isa : Bool) (i : Label) :
    let o := original isa i
    Phantom.claim? 16 o.origin (hook isa i) o.scope o.source = some o.body := by
  cases isa <;> cases i <;> lem_rfl

private theorem allInstances (isa : Bool) (i : Label) (M : Interpretation (project isa).development.world.frag) :
    let o := original isa i
    o.sentence.holds M ↔ ∀ k (u : Term o.origin.frag (n := k) Fin.elim0 .bool),
      Resolved o.origin o.scope [] o.source.val (Inference.forget u.erase) → u.close.holds (M.reduct o.extension.hom) :=
  Phantom.claim_holds_iff _ (exactBody isa i) M

private def tree (isa : Bool) (i : Label) : Goal (project isa) (original isa i) :=
  (goal? (project isa) (original isa i) 16).get (by cases isa <;> cases i <;> lem_rfl)

private def verdict : Label → Bool
  | .p | .q => true
  | .r => false

private theorem atOrigin (isa : Bool) (i : Label) :
    Shallow.curriedOrigin (original isa i) = (∀ _ : TyEnv (original isa i).body.params.length, verdict i = true) := by
  cases isa <;> cases i <;> lem_rfl

private theorem reading (isa : Bool) (i : Label) :
    (∀ δ ρ, Goal.value (tree isa i) δ ρ = true) ↔ verdict i = true := by
  rw [← Goal.holds_iff, Development.obligation_origin]
  change Shallow.originHolds _ ↔ _
  rw [← Shallow.curriedOrigin_eq, atOrigin]
  exact ⟨fun all => all (fun _ => ⟨Unit, ()⟩), fun h _ => h⟩

example (V : HOL4.FromLem.Family.Supply) (i : Label) :
    HOL4.FromLem.Family.family.holds (Development.runtime (project false).development.world)
      (HOL4.FromLem.Family.sentence V (original false i).sentence) ↔ verdict i = true :=
  (Goal.hol4_iff (tree false i) V).trans (reading false i)

example (i : Label) :
    (ToIsabelle.translate (original true i).sentence).holds
      (ToIsabelle.expand (Development.runtime (project true).development.world)) ↔ verdict i = true :=
  (Goal.isabelle_iff (tree true i)).trans (reading true i)

-- Using the outer type argument again at the inner call preserves
-- this Boolean observation, but changes the installed code.
private def duplicate (isa : Bool) : Body (project isa).development.world.frag sig.scheme :=
  Directives.Inline.instantiate (fun _ => Ty.param (0 : Fin 2)) (fun i => i.elim0)
    ((nested isa).value.saved (nested isa).available)

example (isa : Bool) (δ : TyEnv 2) :
    letI := (project isa).development.world.types
    (duplicate isa).value (project isa).development.world.runtime δ = true := by cases isa <;> lem_rfl

example (isa : Bool) :
    (original? (.id _) ["Usepair","nested"] (duplicate isa)).isNone := by cases isa <;> lem_rfl

private def blocked (isa : Bool) : GroupExpressionHook (original isa .q).origin :=
  fun ns ps go ls Γ keys e hint group =>
    let inner := match e.val with
      | .ident x => x.root.val == "g"
      | _ => false
    if inner && ps.isEmpty && hint.isSome then some (reject e.span "refused")
    else hook isa .q ns ps go ls Γ keys e hint group

example (isa : Bool) :
    let o := original isa .q
    (checkClaimKeys 16 o.origin (blocked isa) o.scope o.kind o.source).isOk = false := by cases isa <;> lem_rfl

private def bad := lem_files% [
  "unit.lem" => "let (f,g) = ((fun x -> x),(fun x -> x)) let u = f () assert p : f (g ())",
  "call.lem" => "let (f,g) = ((fun x -> x),(fun x -> x)) assert p : f (g true) false",
  "ann.lem" => "let (f,g) = ((fun x -> x),(fun x -> x)) assert p : f (g (true : unit))"]

example (isa : Bool) :
    bad.val.all (fun f => !(Standard.linkFiles (if isa then .isabelle else .hol) [f]).isOk) := by
  cases isa <;> lem_rfl

/-- The same positive and negative batches are checked with pinned Lem. -/
public def cases : List (List (String × String) × Bool) :=
  (demo.val.map fun f => (f.filename, f.source), true) ::
  (files.val.map fun f => (f.filename, f.source), true) ::
    (bad.val.map fun f => ([(f.filename, f.source)], false))

-- In a free signature, testing the diagonal alone can give the
-- wrong answer. This model does not reinterpret the pair definition.
private abbrev toggle : Scheme := ⟨1, .arr .bool .bool⟩
private noncomputable def flip (A : HOL.Pointed) (b : Bool) : Bool := by
  classical
  exact if Subsingleton A.carrier then b else !b

private noncomputable def model : Interpretation (single toggle) :=
  ⟨.unit, fun | _, .fresh, δ => flip (δ 0)⟩

private def twice (j : Fin 2) : Term (single toggle) (n := 2) Fin.elim0 .bool :=
  let call := fun (i : Fin 2) =>
    Term.global (F := single toggle) (Γ := Fin.elim0) ⟨toggle, .fresh, fun _ => Ty.param i⟩
  .app (call 0) (.app (call j) (.bool true))

private theorem diagonal : (twice 0).close.holds model := by
  intro (δ : TyEnv 2) ρ
  change flip (δ 0) (flip (δ 0) true) = true
  by_cases h : Subsingleton (δ 0).carrier <;> simp [flip, h]

private theorem separate : ¬(twice 1).close.holds model := by
  intro h
  have fail := h (Fin.cases ⟨Unit, ()⟩ (fun _ => ⟨Bool, false⟩)) (fun i => i.elim0)
  change flip ⟨Unit, ()⟩ (flip ⟨Bool, false⟩ true) = true at fail
  have distinct : ¬Subsingleton Bool := fun sub => Bool.noConfusion (sub.elim false true)
  simp [flip, show Subsingleton Unit from inferInstance, distinct] at fail

run_elab do
  for name in [``covered, ``source, ``allInstances, ``reading, ``diagonal, ``separate, ``Phantom.Forwarded.instances,
      ``Phantom.Forwarded.instance_value, ``Phantom.claim_holds_iff] do
    for ax in ← Lean.collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
