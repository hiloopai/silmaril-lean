module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Files
public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Import Lem source bodies and transfer a complete set of proved goals -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow
open Core Elaboration Reconstruction.Expression

variable {t : Surface.Target} {reg : Registry} {w : World} {fs : List Surface.File}
  (b : Build t reg w fs) (path : Key) (sig : Elaboration.Signature)

/-- An ordinary reading retains the original scoped job, exported value and intrinsic tree. -/
abbrev Reading :=
  Read.Definition b path sig (X := fun _ => ordinary sig.params) (fun _ => noForms)
    (fun _ => fun {_ _ _} _ _ => True)

def readDefinition (fuel : Nat) (h : (Read.ordinaryDefinition? b path sig fuel).isSome) :
    Reading b path sig := (Read.ordinaryDefinition? b path sig fuel).get h

/-- Import a saved definition with an explicit search depth. -/
scoped macro "lem_read% " build:term:max key:term:max signature:term:max " depth " fuel:term:max : term =>
  `(readDefinition $build $key $signature $fuel (by lem_rfl))

scoped macro "lem_read% " build:term:max key:term:max signature:term:max : term =>
  `(lem_read% $build $key $signature depth 64)

def importDefinition {ss : Sources} (d : Standard.Linked t ss) (k : Key) (s : Elaboration.Signature)
    (h : (Read.Mixed.public? (Read.Mixed.standard d) k s).isSome) :
    Read.Mixed.Certificate (Read.Mixed.standard d) k s :=
  (Read.Mixed.public? (Read.Mixed.standard d) k s).get h

/-- Use the mixed reader and the linked Standard pattern and vector profiles. -/
scoped macro "lem_import% " linked:term:max key:term:max signature:term:max : term =>
  `(importDefinition $linked $key $signature (by lem_rfl))

variable {b path sig}

/-- Interpret the source syntax directly in the final runtime. -/
def Reading.meaning (u : Reading b path sig) (δ : TyEnv sig.params.length) : @Val _ w.types δ sig.result :=
  letI := w.types
  u.result.tree.denote (b.world.runtimeAt b.files.extension.types_eq) δ noForms (fun i => i.elim0)

private theorem library {D : TypeModel} (eq : w.types = D) (on : w.rules.isSome) :
    letI := D
    (w.runtimeAt eq).reduct w.data = Data.model ∧ (w.runtimeAt eq).reduct w.lists = Lists.model := by
  cases eq
  exact ⟨w.dataLaw on, w.listsLaw on⟩

/-- Standard links enable the data and list laws. No extension meanings are needed. -/
theorem Reading.meaning_eq (u : Reading b path sig) (δ : TyEnv sig.params.length)
    (on : w.rules.isSome := by rfl) : u.meaning δ = u.value.apply δ := by
  obtain ⟨data, lists⟩ := library b.files.extension.types_eq (b.files.extension.rules_eq.symm ▸ on)
  exact (u.denotes δ noForms data lists (fun op => nomatch op)).symm

theorem Reading.stored (u : Reading b path sig) :
    CrossTarget.Scheduled.Stored b.world u.value.key (u.value.saved u.available) := by
  let x := (b.world.bodyAt u.value.key).get u.available
  have eq : x.scheme = sig.scheme := (Sigma.mk.inj (Option.some.inj (x.found.symm.trans u.value.found))).1
  exact ⟨x, (Option.some_get _).symm, Sigma.ext eq (eqRec_heq eq x.term).symm⟩

/-- In any admitted model the exported symbol implements this tree if data and
lists have their standard meanings and the key was introduced by the link. -/
theorem Reading.admitted (u : Reading b path sig) {P : Development.InstallPolicy}
    {C : Development.Contract w.frag} (N : (Development.linked b P C).Model)
    (fresh : w.lookup u.value.key = none := by rfl) :
    letI := N.val.types
    N.val.terms.reduct b.world.data = Data.model → N.val.terms.reduct b.world.lists = Lists.model →
    ∀ δ, N.val.terms sig.scheme u.value.symbol δ =
      u.result.tree.denote N.val.terms δ noForms (fun i => i.elim0) := by
  intro data lists δ
  exact (congrFun (Standard.Denotation.stored P b.files.extension C fresh u.value.found u.stored N.property) δ).trans
    (congrFun (u.result.eval data lists (fun op => nomatch op)) _)

open Development.Target

/-- Truth of every defining equation and selected goal in a compilation. -/
def compiledHolds {α : Type} (c : Compilation α) (sat : α → Prop) : Prop :=
  (∀ row ∈ c.equations, sat row.2) ∧ (∀ row ∈ c.goals, sat row.2)

/-- The three coherent interpretations of one link. Source target selection is fixed in `b`. -/
def TargetsHold (b : Build t reg w fs) : Prop :=
  let M := Development.runtime b.world
  compiledHolds (compileHOL b) (ToHOL.family.holds M) ∧
  (∀ V, compiledHolds (compileHOL4 b V) (HOL4.FromLem.Family.family.holds M)) ∧
  compiledHolds (compileIsabelle b) (fun q => q.holds (ToIsabelle.expand M))

theorem targets_iff (b : Build t reg w fs) : TargetsHold b ↔ ∀ q ∈ b.obligations, originHolds q :=
  ⟨fun h => (compileHOL_correct b).2.mp h.1.2, fun h =>
    ⟨⟨(compileHOL_correct b).1, (compileHOL_correct b).2.mpr h⟩,
     fun V => ⟨(compileHOL4_correct b V).1, (compileHOL4_correct b V).2.mpr h⟩,
     ⟨(compileIsabelle_correct b).1, (compileIsabelle_correct b).2.mpr h⟩⟩⟩

theorem NamedObligation.curried_eq (q : NamedObligation b path) : q.Holds = curriedOrigin q.claim :=
  (holds_origin q.claim).trans (curriedOrigin_eq q.claim).symm

theorem TargetsHold.goal (h : TargetsHold b) (q : NamedObligation b path) : q.Holds :=
  (holds_origin q.claim).mpr ((targets_iff b).mp h _ (List.mem_of_find?_eq_some q.found))

def NamedObligation.proved {q : NamedObligation b path} (h : q.Holds) :
    {x : Obligation b.world // originHolds x} :=
  ⟨q.claim, (holds_origin q.claim).mp h⟩

/-- Check coverage against the actual obligations, even when names repeat. -/
theorem targets_of_proofs (ps : List {x : Obligation b.world // originHolds x})
    (cover : b.obligations = ps.map Subtype.val) : TargetsHold b := by
  apply (targets_iff b).mpr
  rw [cover]; rintro q h; obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
  exact p.property

/-- Supply proofs of named goals in link order. The kernel checks complete coverage. -/
scoped macro "lem_targets " "[" proofs:term,* "]" : tactic =>
  `(tactic| exact targets_of_proofs [$[NamedObligation.proved $proofs],*] (by lem_rfl))

end Silmaril.Logic.Lem.Shallow
