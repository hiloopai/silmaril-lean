module

public import Silmaril.SSA.HigherEEC.HeapConnectives
import Silmaril.Proofs.SSA.HigherEEC.HeapConnectives

/-! # Evaluating and substituting structural sections in the heap model -/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural

open CategoryTheory Limits
open _root_.SSA (NomSepAlg)
open HeapSlice (Family Hom)
open HeapLocal (Store monadOver)
open HeapLocal.Algebra (Alg Free freeMap inject structuralCopower feedbackPower feedbackCopower homAlg applyHom underlying)

noncomputable section

variable {A H B C : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H]
  {b : Bool} (P Q : Alg A H b)

/-- Evaluation of a wand-valued context is pointwise. -/
theorem section_pick (f : B → (P ⟶ Q)) (i : B) :
    (pick i).comp (contextSections P Q B f) = linearPoint P Q (f i) :=
  Silmaril.Proofs.SSA.HigherEEC.HeapConnectives.section_pick P Q f i

theorem section_reidx (f : B → (P ⟶ Q)) (u : C → B) :
    contextSections P Q C (f ∘ u) = (changeData u).comp (contextSections P Q B f) :=
  Hom.ext fun i => congrArg (fun g : Hom (HeapSlice.unit A H) _ => g ())
    ((section_pick P Q (f ∘ u) i).trans (section_pick P Q f (u i)).symm)

/-- Applying the separating wand to the actual stoup is just application of
the selected algebra homomorphism. No copy of the stoup is supplied. -/
theorem section_apply (f : B → (P ⟶ Q)) :
    applyHom P Q (contextSections P Q B f) =
      (bundleIso B P.A).hom ≫ assemble P.A (fun i => underlying (f i)) :=
  Silmaril.Proofs.SSA.HigherEEC.HeapConnectives.section_apply P Q f

/-- Linearity in the stoup is necessary and sufficient for a map with a
discrete parameter to arise from a unique structural judgment. -/
theorem linearRight_iff (k : Hom (HeapSlice.tensor (discrete B) P.A) Q.A) :
    HeapLocal.Algebra.LinearRight (discrete B) P Q k ↔
      ∃! f : B → (P ⟶ Q), (bundleIso B P.A).hom ≫ assemble P.A (fun i => underlying (f i)) = k :=
  Silmaril.Proofs.SSA.HigherEEC.HeapConnectives.linearRight_iff P Q k

variable (X : Family A H)

/-- Every contextual computation of the doubled model is exactly a pair
of equivariant sections, with opposite variance on the second side. -/
def heapSections (B : Type) (P Q : Alg A H true × Alg A H true) :
    (B ⟶ (heapModel X).hom P Q) ≃
      Hom (discrete B) (homAlg P.1 Q.1).A × Hom (discrete B) (homAlg Q.2 P.2).A where
  toFun f := (contextSections P.1 Q.1 B (fun i => (f i).1), contextSections Q.2 P.2 B (fun i => (f i).2))
  invFun g := ↾fun i => ((contextSections P.1 Q.1 B).symm g.1 i, (contextSections Q.2 P.2 B).symm g.2 i)
  left_inv _ := _root_.SSA.TypeModel.hom_ext' fun i => Prod.ext
    (congrFun ((contextSections P.1 Q.1 B).symm_apply_apply _) i)
    (congrFun ((contextSections Q.2 P.2 B).symm_apply_apply _) i)
  right_inv g := Prod.ext ((contextSections P.1 Q.1 B).apply_symm_apply g.1)
    ((contextSections Q.2 P.2 B).apply_symm_apply g.2)

theorem heapSections_reidx (P Q : Alg A H true × Alg A H true) (f : B ⟶ (heapModel X).hom P Q)
    (u : C ⟶ B) : heapSections X C P Q (u ≫ f) =
      ((changeData u).comp (heapSections X B P Q f).1, (changeData u).comp (heapSections X B P Q f).2) :=
  Prod.ext (section_reidx P.1 Q.1 (fun i => (f i).1) u) (section_reidx Q.2 P.2 (fun i => (f i).2) u)

theorem return_pick (b : Bool) (i : B) :
    inject (Free b X) i ≫ (dataReturn b B X).hom = freeMap b (slot X i) :=
  Silmaril.Proofs.SSA.HigherEEC.HeapConnectives.return_pick X b i

/-- The two constructions of the return object agree as
isomorphisms, including the direction from a resource back to the copower. -/
theorem freeCopies_eq (b : Bool) (B : Type) :
    structuralCopower X b B (Free b X) ≪≫ dataReturn b B X = freeCopies X (monadOver A H b) B := by
  apply Iso.ext; apply Sigma.hom_ext; intro i
  erw [Iso.trans_hom, ← Category.assoc, HeapLocal.Algebra.copowerIso_inject, return_pick, freeCopies_slot]

theorem feedback_return (B : Type) (Q : Alg A H true) :
    (feedbackCopower X B (Free true X) Q).1 ≪≫ dataReturn true B X =
      freeCopies X (monadOver A H true) B :=
  freeCopies_eq X true B

theorem feedback_label (B : Type) (P : Alg A H true) :
    (feedbackPower X B P (Free true X)).2.symm ≪≫ dataReturn true B X =
      freeCopies X (monadOver A H true) B :=
  freeCopies_eq X true B

end
end Silmaril.SSA.HigherEEC.Structural
