module

public import Silmaril.Logic.Institution.Solving.Defs
public import Silmaril.Logic.Reduction.Thms
import Silmaril.Proofs.Logic.Institution.Solving.Basic

@[expose] public section

namespace Silmaril.Logic.Institution

open CategoryTheory

universe u v w m₁ m₂

/-- A goal is a semantic consequence exactly when adding its semantic
complement makes the assumptions unsatisfiable. The room needs only a
complement for this goal. -/
theorem Room.entails_iff_unsatisfiable_insert {R : Room.{w, m₁, m₂}} {Γ : Set R.Sen}
    {φ negφ : R.Sen} (complement : ∀ M, R.Sat M negφ ↔ ¬ R.Sat M φ) :
    R.Entails Γ φ ↔ R.Unsatisfiable (insert negφ Γ) :=
  Proofs.Logic.Institution.Solving.entails_iff_unsatisfiable_insert complement

/-- A sound logical system establishes validity over the same presentation
and local assumptions. -/
theorem Metatheory.LogicalSystem.derivesOver_sound {Sign : Type u} [Category.{v} Sign]
    {L : Metatheory.LogicalSystem.{u, v, w, m₁, m₂} Sign} (sound : L.Sound)
    {P : Presentation L.I} {Γ : Set (L.I.obj P.sig).Sen} {φ : (L.I.obj P.sig).Sen}
    (h : L.DerivesOver P Γ φ) : P.Entails Γ φ :=
  sound P.sig (P.axioms ∪ Γ) φ h

/-- Source UNSAT also implies UNSAT of the translated obligation. -/
theorem Corridor.unsatReduction_complete {R₁ R₂ : Room.{w, m₁, m₂}} {c : R₁ ⟶ R₂}
    (expansive : c.ElemExpansive) : (c.unsatReduction expansive).Complete :=
  SoundReduction.complete_ofFunction _ _ fun _ h => c.unsatisfiable_map h

end Silmaril.Logic.Institution
