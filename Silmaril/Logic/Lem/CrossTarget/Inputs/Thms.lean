module

public import Silmaril.Logic.Lem.CrossTarget.Inputs.Defs
public import Silmaril.Logic.Lem.ToHOL.Shared.Thms

/-! # Satisfaction and consequence across separately selected Lem histories -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget.Inputs
open Core
open Development (InstallPolicy Contract CoversInstances)
open Development.Target (permitted)
open Standard.VerifiedTargets (Imports restore restore_free)

variable {t reg w fs} {b : Elaboration.Build t reg w fs}
  {F : Fragment} {ι : Type*} {matrix : ι → Sentence F} (s : Selection b matrix)

/-- Reconstruction satisfies the checked definitions even before the
import and installation policies are tested. -/
theorem Selection.holds_iff (I : Interpretation (Imports b.files.extension)) (i : ι) :
    (s.job i).val.sentence.holds (restore b.files.extension I) ↔ (matrix i).holds (I.reduct s.slots) := by
  obtain ⟨h, eq⟩ := restore_free b.files.extension I
  rw [← Standard.VerifiedTargets.holds_iff b.files.extension h, eq, s.residual i, Sentence.holds_map]

theorem Selection.entails_iff (P : InstallPolicy) (C : Contract w.frag) (ps : Set ι) (q : ι) :
    s.Entails P C ps q ↔ ∀ I, permitted P b.files.extension C I →
      (∀ i ∈ ps, (matrix i).holds (I.reduct s.slots)) → (matrix q).holds (I.reduct s.slots) := by
  refine (ToHOL.Shared.inputs_iff b P C _ _).trans (forall_congr' fun I => imp_congr_right fun _ => ?_)
  exact imp_congr (Set.forall_mem_image.trans (forall₂_congr fun i _ => s.holds_iff I i)) (s.holds_iff I q)

variable {u reg' v gs} {c : Elaboration.Build u reg' v gs}
  {l : Selection b matrix} {P : InstallPolicy} {C : Contract w.frag}
  {r : Selection c matrix} {Q : InstallPolicy} {D : Contract v.frag} {ps : Set ι} {q : ι}

/-- On common carriers it suffices to match the references actually
used, with their original type arguments, at every pointed assignment. -/
theorem Joint.of_slots
    (h : ∀ J, permitted Q c.files.extension D J →
      letI := J.types
      ∃ M : Model (Imports b.files.extension), permitted P b.files.extension C ⟨J.types, M⟩ ∧
        ∀ i ∈ insert q ps, ∀ δ x, x ∈ ToHOL.refs (matrix i).body →
          x.eval (M.reduct l.slots) δ = x.eval (J.terms.reduct r.slots) δ) :
    Joint l P C r Q D ps q := by
  intro J ok; obtain ⟨M, allowed, eq⟩ := h J ok
  exact ⟨_, allowed, fun i hi => .of_slots _ _ _ (fun δ x hx => (eq i (.inr hi) δ x hx).symm),
    .of_slots _ _ _ (eq q (.inl rfl))⟩

theorem Joint.entails (cover : Joint l P C r Q D ps q) (h : l.Entails P C ps q) : r.Entails Q D ps q := by
  refine (r.entails_iff Q D ps q).mpr fun J ok premises => ?_
  obtain ⟨I, allowed, back, goal⟩ := cover J ok
  exact goal.holds ((l.entails_iff P C ps q).mp h I allowed fun i hi => (back i hi).holds (premises i hi))

theorem Joint.entails_iff (out : Joint l P C r Q D ps q) (back : Joint r Q D l P C ps q) :
    l.Entails P C ps q ↔ r.Entails Q D ps q :=
  ⟨out.entails, back.entails⟩

end Silmaril.Logic.Lem.CrossTarget.Inputs
