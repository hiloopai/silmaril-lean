module

public import Silmaril.Logic.Lem.ToHOL.Shared.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Institution
public import Silmaril.Logic.Isabelle.Logics.HOL.Thms

/-! # A shared Isabelle/HOL signature for the schemas of a checked Lem history -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared.Schema
open Core Lem.ToHOL.Shared
open Lem.ToHOL.Shared.Schema (layout binding sequent width bound goal equations)
open Development (linked Contract InstallPolicy)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports restore includeImports)

universe u
variable {F : Fragment} (xs : List (Entry F)) [DecidableEq (Ref F (width xs))]

abbrev room := (Isabelle.rooms.{u} Isabelle.HOL.Native.theory).obj (layout xs).sign

noncomputable def judgment (i : {i // i ∈ xs}) := Isabelle.HOL.translate (sequent xs i)

/-- Retain the binding when using this Pure judgment in the existing
institution of coherent Isabelle/HOL specializations. -/
noncomputable def assertion (i : {i // i ∈ xs}) : Judgment F :=
  Judgment.ofAssertion (family.atBinding (binding xs) (judgment xs i))

theorem holds_iff (N : Target F) (i : {i // i ∈ xs}) :
    (assertion xs i).holds N ↔ Lem.ToHOL.family.holds (restrict N) i.val.2.source :=
  ((fromHOL.ρ.app F).sat (restrict N) (Lem.ToHOL.Shared.Schema.assertion xs i)).trans
    (Lem.ToHOL.Shared.Schema.holds_iff _ xs i)

/-- Compare an independently supplied Native model by its object carriers
and slots. The Pure judgment is determined by the HOL axioms. -/
theorem at_model (M : Interpretation F) {δ : TyEnv (width xs)} (N : (room.{u} xs).Mod)
    (R : Lem.ToHOL.Representation (binding xs) M.terms δ N.obj.as.object) (i : {i // i ∈ xs}) :
    (room xs).Sat N (judgment xs i) ↔ i.val.2.At M (δ ∘ Fin.castLE (bound xs i)) :=
  ((Isabelle.Logics.HOL.fromNative.ρ.app _).sat N (sequent xs i)).trans
    (Lem.ToHOL.Shared.Schema.at_model M xs i R)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs) [DecidableEq (Ref b.world.frag (width xs))]

/-- All judgments at this assignment are tested in this one expansion. -/
noncomputable def project (I : Interpretation (Imports b.files.extension)) (δ : TyEnv (width xs)) :
    (room.{0} xs).Mod :=
  Isabelle.Logics.HOL.expand (Lem.ToHOL.Shared.Schema.project I δ)

variable (I : Interpretation (Imports b.files.extension))

theorem project_iff (i : {i // i ∈ xs}) :
    (∀ δ, (room xs).Sat (project I δ) (judgment xs i)) ↔
      Lem.ToHOL.family.holds (restore b.files.extension I) i.val.2.source :=
  (forall_congr' (fun _ => Isabelle.HOL.translate_valid _ rfl _)).trans
    (Lem.ToHOL.Shared.Schema.project_iff I i)

theorem goal_iff (q : Goal b) :
    (∀ δ, (room xs).Sat (project I δ) (judgment xs (goal inc q))) ↔
      q.val.sentence.holds (restore b.files.extension I) :=
  (project_iff I (goal inc q)).trans (Lem.ToHOL.Shared.goal_iff b _ q)

/-- The ordinary equations are automatic. A scheduled instance or
primitive law used as an additional axiom still needs justification. -/
theorem models_iff (E : Set {i // i ∈ xs}) :
    (∀ δ, project I δ ∈ (room xs).modelsOf (Isabelle.HOL.translate '' (equations inc ∪ sequent xs '' E))) ↔
      ∀ i ∈ E, Lem.ToHOL.family.holds (restore b.files.extension I) i.val.2.source := by
  have e := (Isabelle.Logics.HOL.fromNative.{0}.ρ.app (layout xs).sign).preimage_modelsOf
    (equations inc ∪ sequent xs '' E)
  erw [← e]
  exact Lem.ToHOL.Shared.Schema.models_iff inc I E

variable (P : InstallPolicy) (C : Contract w.frag) (ps : Set (Goal b)) (q : Goal b)

/-- Installation permission and the shared defining equations characterize
admission for any represented family of Native models. -/
theorem admitted_iff (M : Interpretation b.world.frag) (N : TyEnv (width xs) → (room.{u} xs).Mod)
    (R : ∀ δ, Lem.ToHOL.Representation (binding xs) M.terms δ (N δ).obj.as.object) :
    M ∈ (linked b P C).contract.admitted ↔
      (∀ δ, N δ ∈ (room xs).modelsOf (Isabelle.HOL.translate '' equations inc)) ∧
        permitted P b.files.extension C (M.reduct (includeImports b.files.extension)) := by
  have e := (Isabelle.Logics.HOL.fromNative.{u}.ρ.app (layout xs).sign).preimage_modelsOf (equations inc)
  erw [← e]
  exact Lem.ToHOL.Shared.Schema.admitted_iff P C inc M (fun δ => (N δ).obj.as.object) R

/-- Projected consequence tests whole premises across assignments of the
same permitted primitive table. -/
theorem entails_iff :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, ∀ δ, (room xs).Sat (project I δ) (judgment xs (goal inc p))) →
        ∀ δ, (room xs).Sat (project I δ) (judgment xs (goal inc q)) := by
  simp only [goal_iff]
  exact inputs_iff b P C ps q

/-- Consequence in the admitted institution for the same shared judgments. -/
theorem room_entails_iff :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ((Development.Target.plain comorphism).room (linked b P C)).Entails
        ((fun p => assertion (F := b.world.frag) xs (goal inc p)) '' ps)
        (assertion (F := b.world.frag) xs (goal inc q)) :=
  Lem.ToHOL.Shared.Schema.post_entails_iff P C inc ps q
    (fromHOL.comp nativePresentation) (fromHOL_expansive.comp nativePresentation_expansive)

/-- An entailment in the unrestricted native room is sufficient. -/
theorem borrow (E : Set {i // i ∈ xs})
    (extra : ∀ I, permitted P b.files.extension C I → ∀ i ∈ E,
      Lem.ToHOL.family.holds (restore b.files.extension I) i.val.2.source)
    (h : (room.{0} xs).Entails
      (Isabelle.HOL.translate '' (equations inc ∪ sequent xs '' E ∪ sequent xs '' (goal inc '' ps)))
      (judgment xs (goal inc q))) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence :=
  Lem.ToHOL.Shared.Schema.borrow P C inc E ps q extra ((Isabelle.Logics.HOL.entails_iff _ _).mpr h)

/-- The Standard linker pins both the initial table and the installed batches. -/
theorem adapted_iff {r T js} (a : Elaboration.DevelopmentWith r T js)
    {ys : List (Entry a.world.frag)} (h : entries a ⊆ ys)
    [DecidableEq (Ref a.world.frag (width ys))] (p : Goal a) :
    ((Development.Target.plain comorphism).room (Development.adapted a)).Entails ∅
      (assertion (F := a.world.frag) ys (goal h p)) ↔ p.val.sentence.holds (Development.runtime a.world) := by
  have e := room_entails_iff h Development.pinned (Development.fixed _) ∅ p
  erw [Set.image_empty, Set.image_empty] at e
  exact e.symm.trans (Development.adapted_sentence a _)

end Silmaril.Logic.Lem.ToIsabelle.Shared.Schema
