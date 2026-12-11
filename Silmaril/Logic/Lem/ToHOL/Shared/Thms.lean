module

public import Silmaril.Logic.Lem.ToHOL.Shared.Schema
import Silmaril.Proofs.Logic.Lem.ToHOL.Shared.Inputs

/-! # Native HOL sequents over a joint projection of permitted Lem inputs -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared
open Core
open Development (linked Contract InstallPolicy)
open Development.Target (hol permitted permitted_iff)
open Standard.VerifiedTargets (Imports includeImports restore restore_reduct)
open Institution.Metatheory.HOL (room)

/-- Extracting the primitives and recomputing definitions preserves the entire
starting interpretation, even when an installation rejects the result. -/
theorem restore_initial {u v} (e : Elaboration.Extension u v) (M : Interpretation v.frag) :
    (restore e (M.reduct (includeImports e))).reduct e.hom = M.reduct e.hom :=
  Proofs.restore_initial e M

variable {t reg w fs} (b : Elaboration.Build t reg w fs) (P : InstallPolicy) (C : Contract w.frag)

/-- All models are obtained from the primitive inputs, including installations.
The input test can inspect earlier definitions at the installation site. -/
theorem inputs_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, p.val.sentence.holds (restore b.files.extension I)) →
        q.val.sentence.holds (restore b.files.extension I) :=
  Proofs.inputs_iff b P C ps q

theorem nonempty_iff :
    Nonempty (linked b P C).Model ↔ ∃ I, permitted P b.files.extension C I :=
  ⟨fun ⟨M⟩ => ⟨_, (hol.admitted_iff P _ C _).mp M.property |>.2⟩,
    fun ⟨I, h⟩ => ⟨⟨_, (permitted_iff P _ C I).mp h⟩⟩⟩

theorem law_holds (I : Interpretation (Imports b.files.extension)) (i : Site b) (hi : i ∈ laws b) :
    family.holds (restore b.files.extension I) i.val.2.source :=
  (solves_iff b _).mpr
    ((hol.solves_iff _ _).mpr (restore_reduct _ (Standard.VerifiedTargets.restore_free _ I).1)) i hi

namespace Schema

variable {b} {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs)

variable [DecidableEq (Ref b.world.frag (width xs))]

def equations := sequent xs '' (site inc '' laws b)

section
universe z
variable (M : Interpretation b.world.frag) (N : TyEnv (width xs) → HOLLight.Model.{z} (layout xs).sig)
  (R : ∀ δ, Representation (binding xs) M.terms δ (N δ))
include R

theorem solves_iff :
    (∀ δ, .mk (N δ) ∈ (room (layout xs).sign).modelsOf (equations inc)) ↔ hol.Solves b.files.extension M := by
  have h (i : Site b) := represented_iff M xs (site inc i) N R
  refine ⟨fun hs => (Shared.solves_iff b M).mp fun i hi => (h i).mp (fun δ => hs δ _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩), ?_⟩
  rintro hs δ _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact (h i).mpr ((Shared.solves_iff b M).mpr hs i hi) δ

/-- Given carrier and slot agreement with a candidate table, check its
definitions jointly in the native models and its input policy separately. -/
theorem admitted_iff :
    M ∈ (linked b P C).contract.admitted ↔
      (∀ δ, .mk (N δ) ∈ (room (layout xs).sign).modelsOf (equations inc)) ∧
        permitted P b.files.extension C (M.reduct (includeImports b.files.extension)) :=
  (hol.admitted_iff P _ C M).trans (and_congr_left' (solves_iff inc M N R).symm)
end

/-- Evaluate only the primitive inputs and the reconstructed definitions
when assigning slots. No entry is assigned the truth value of a job. -/
def project (I : Interpretation (Imports b.files.extension)) (δ : TyEnv (width xs)) :
    HOLLight.Model.{0} (layout xs).sig :=
  (binding xs).model (restore b.files.extension I).terms δ

variable (I : Interpretation (Imports b.files.extension))

theorem project_iff (i : {i // i ∈ xs}) :
    (∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs i)) ↔
      family.holds (restore b.files.extension I) i.val.2.source :=
  holds_iff _ xs i

theorem goal_iff (q : Goal b) :
    (∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs (goal inc q))) ↔
      q.val.sentence.holds (restore b.files.extension I) :=
  (project_iff I (goal inc q)).trans (Shared.goal_iff b _ q)

/-- The reconstructed ordinary definitions solve the equations even
when an installation policy rejects the supplied primitive table. -/
theorem solves (δ : TyEnv (width xs)) :
    .mk (project I δ) ∈ (room (layout xs).sign).modelsOf (equations inc) := by
  rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  exact (project_iff I (site inc i)).mpr (law_holds b I i hi) δ

/-- Equations and extra assumptions are tested in the very same model. -/
theorem models_iff (E : Set {i // i ∈ xs}) :
    (∀ δ, .mk (project I δ) ∈ (room (layout xs).sign).modelsOf (equations inc ∪ sequent xs '' E)) ↔
      ∀ i ∈ E, family.holds (restore b.files.extension I) i.val.2.source := by
  refine ⟨fun h i hi => (project_iff I i).mp (fun δ => h δ _ (.inr ⟨i, hi, rfl⟩)), ?_⟩
  rintro h δ _ (he | ⟨i, hi, rfl⟩)
  exacts [solves inc I δ _ he, (project_iff I i).mpr (h i hi) δ]

/-- Premises hold at *all* assignments of one permitted input before
testing the conclusion. This order also covers unrelated type contexts. -/
theorem entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, ∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs (goal inc p))) →
        ∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs (goal inc q)) := by
  simp only [goal_iff]
  exact inputs_iff b P C ps q

/-- Native entailment suffices for source entailment. Additional scheduled assumptions
must be justified for permitted inputs. Use `law_holds` and `Row.instance_of_holds`
for defining equations at the types actually used by the goals. -/
theorem borrow (E : Set {i // i ∈ xs}) (ps : Set (Goal b)) (q : Goal b)
    (extra : ∀ I, permitted P b.files.extension C I → ∀ i ∈ E,
      family.holds (restore b.files.extension I) i.val.2.source)
    (h : (room.{0} (layout xs).sign).Entails
      (equations inc ∪ sequent xs '' E ∪ sequent xs '' (goal inc '' ps)) (sequent xs (goal inc q))) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence := by
  apply (entails_iff P C inc ps q).mpr
  rintro I ok hp δ; apply h; rintro _ (he | ⟨_, ⟨p, hm, rfl⟩, rfl⟩)
  exacts [(models_iff inc I E).mpr (extra I ok) δ _ he, hp p hm δ]

universe u v
open Silmaril.Inst (Comorphism)
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}}

/-- In the admitted target room, replace the component-local assertions by
the shared ones. This comparison survives any model-expansive postcomposition. -/
theorem post_entails_iff (ps : Set (Goal b)) (q : Goal b)
    (f : Comorphism Lem.ToHOL.institution B) (hf : f.ModelExpansive) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ((Development.Target.plain (Lem.ToHOL.lower.comp f)).room (linked b P C)).Entails
        ((fun p => f.sen b.world.frag (assertion xs (goal inc p))) '' ps)
        (f.sen b.world.frag (assertion xs (goal inc q))) :=
  Proofs.post_entails_iff P C inc ps q f hf

theorem room_entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ((Development.Target.plain Lem.ToHOL.lower).room (linked b P C)).Entails
        ((fun p => assertion (F := b.world.frag) xs (goal inc p)) '' ps)
        (assertion (F := b.world.frag) xs (goal inc q)) :=
  post_entails_iff P C inc ps q (.id _) (fun _ M => ⟨M, rfl⟩)

end Schema
end Silmaril.Logic.Lem.ToHOL.Shared
