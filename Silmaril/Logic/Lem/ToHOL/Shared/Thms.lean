module

public import Silmaril.Logic.Lem.ToHOL.Shared.Schema
import Silmaril.Proofs.Logic.Lem.ToHOL.Shared.Inputs

/-! # Native HOL sequents over a joint projection of permitted Lem inputs -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToHOL.Shared
open Core
open Development (linked Contract InstallPolicy)
open Development.Target (hol permitted permitted_iff)
open Standard.VerifiedTargets (Imports restore restore_reduct)
open Institution.Metatheory.HOL (room)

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

namespace Schema

variable {b} {xs : List (Entry b.world.frag)} (inc : entries b ⊆ xs)

/-- A schedule may add checked instances or primitive equations to
the original rows. Inclusion never makes the extra rows axioms. -/
def site (i : Site b) : {i // i ∈ xs} := ⟨i.val, inc i.property⟩

def goal (q : Goal b) := site inc (goalSite b q)

variable [DecidableEq (Ref b.world.frag (width xs))]

def equations := sequent xs '' (site inc '' laws b)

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
  exact (project_iff I (site inc i)).mpr ((solves_iff b _).mpr
    ((hol.solves_iff _ _).mpr (restore_reduct _ (Standard.VerifiedTargets.restore_free _ I).1)) i hi) δ

/-- Premises hold at *all* assignments of one permitted input before
testing the conclusion. This order also covers unrelated type contexts. -/
theorem entails_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, ∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs (goal inc p))) →
        ∀ δ, (room (layout xs).sign).Sat (.mk (project I δ)) (sequent xs (goal inc q)) := by
  simp only [goal_iff]
  exact inputs_iff b P C ps q

end Schema
end Silmaril.Logic.Lem.ToHOL.Shared
