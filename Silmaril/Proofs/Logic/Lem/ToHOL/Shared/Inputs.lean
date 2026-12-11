module

public import Silmaril.Logic.Lem.ToHOL.Shared.Schema

public section
namespace Silmaril.Logic.Lem.ToHOL.Shared.Proofs
open Core Standard.VerifiedTargets
open Development (linked Contract InstallPolicy)
open Development.Target (permitted permitted_iff)

variable {t reg w fs} (b : Elaboration.Build t reg w fs) (P : InstallPolicy) (C : Contract w.frag)

theorem inputs_iff (ps : Set (Goal b)) (q : Goal b) :
    (Development.plain.room (linked b P C)).Entails ((fun i => i.val.sentence) '' ps) q.val.sentence ↔
      ∀ I, permitted P b.files.extension C I →
        (∀ p ∈ ps, p.val.sentence.holds (restore b.files.extension I)) →
        q.val.sentence.holds (restore b.files.extension I) := by
  constructor
  · intro h I ok hp
    apply h ⟨_, (permitted_iff P _ C I).mp ok⟩
    rintro _ ⟨i, hi, rfl⟩
    exact hp i hi
  · intro h M hp
    have e := restore_reduct b.files.extension M.property
    have ok := (permitted_iff P _ C _).mpr (e.symm ▸ M.property)
    specialize h _ ok
    rw [e] at h
    exact h (fun i hi => hp _ ⟨i, hi, rfl⟩)

end Silmaril.Logic.Lem.ToHOL.Shared.Proofs
