module

public import Silmaril.SSA.HeapLocal.Copower.Thms
public import Silmaril.SSA.HigherEEC.HeapModel

import Silmaril.Proofs.SSA.HeapLocal.Structural

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory Limits HigherEEC.Structural
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {B : Type} {P Q R : Alg A H b}

theorem sections_comp (f : P ⟶ Q) (g : Q ⟶ homAlg (values A H b B) R) (i : B) :
    sections B P R (f ≫ g) i = f ≫ sections B Q R g i :=
  Proofs.sections_comp f g i

theorem sections_project (f : P ⟶ homAlg (values A H b B) Q) (i : B) :
    sections B P Q f i = f ≫ project Q i :=
  (congrArg (fun g => sections B P Q g i) (Category.comp_id f).symm).trans (sections_comp f (𝟙 _) i)

theorem project_ext {f g : P ⟶ homAlg (values A H b B) Q}
    (h : ∀ i : B, f ≫ project Q i = g ≫ project Q i) : f = g :=
  (sections B P Q).injective (funext fun i => by rw [sections_project, sections_project, h])

noncomputable def tabulate (B : Type) (Q : Alg A H b) : powerOf B Q ⟶ homAlg (values A H b B) Q :=
  (sections B _ Q).symm (Pi.π (fun _ : B => Q))

theorem tabulate_project (Q : Alg A H b) (i : B) :
    tabulate B Q ≫ project Q i = Pi.π (fun _ : B => Q) i := by
  rw [← sections_project, tabulate, Equiv.apply_symm_apply]

/-- A Set-indexed power is the linear function space out of free discrete values. -/
noncomputable def powerIso (B : Type) (Q : Alg A H b) :
    powerOf B Q ≅ homAlg (values A H b B) Q where
  hom := tabulate B Q
  inv := Pi.lift (project Q)
  hom_inv_id := Pi.hom_ext _ _ fun i => by
    rw [Category.assoc, Pi.lift_comp_π, tabulate_project, Category.id_comp]
  inv_hom_id := project_ext fun i => by
    rw [Category.assoc, tabulate_project, Pi.lift_comp_π, Category.id_comp]

variable (X : Family A H) (b : Bool) (B : Type) (P : Alg A H b)

/-- Compare the actual HigherEEC copower, for any choice of resource interface. -/
noncomputable def structuralCopower :
    Iso (C := Alg A H b) ((heapBase X b).cop B P) (tensorAlg (values A H b B) P) :=
  copowerIso B P

/-- Compare the structural power with the closed separating construction. -/
noncomputable def structuralPower :
    Iso (C := Alg A H b) ((heapBase X b).pow B P) (homAlg (values A H b B) P) :=
  powerIso B P

theorem structural_inn (i : B) :
    (heapBase X b).inn B P i ≫ (structuralCopower X b B P).hom = inject P i :=
  copowerIso_inject P i

theorem structural_ev (i : B) :
    (structuralPower X b B P).hom ≫ project P i = (heapBase X b).ev B P i :=
  tabulate_project P i

variable (Q : Alg A H b) {Γ : Type} (f : Γ × B → (P ⟶ Q)) (γ : Γ)

theorem structural_cocur :
    (structuralCopower X b B P).inv ≫
      (heapBase X b).cocur (Γ := Γ) (A := B) (P := P) (Q := Q) (↾f) γ =
    (indexed B P Q).symm (fun i => f (γ, i)) := rfl

theorem structural_cur :
    (heapBase X b).cur (Γ := Γ) (A := B) (P := P) (Q := Q) (↾f) γ ≫
      (structuralPower X b B Q).hom = (sections B P Q).symm (fun i => f (γ, i)) := by
  apply (sections B P Q).injective
  funext i
  erw [sections_project, Category.assoc, structural_ev, Equiv.apply_symm_apply]; exact Pi.lift_comp_π _ i

/-- In the partial feedback model the second component is opposite.
Its copower uses the internal hom. -/
noncomputable def feedbackCopower (X : Family A H) (B : Type) (P Q : Alg A H true) :
    let C := (heapModel X).toModel.cop B (P, Q)
    let V := values A H true B
    Iso (C := Alg A H true) C.1 (tensorAlg V P) × Iso (C := Alg A H true) (homAlg V Q) C.2 :=
  (structuralCopower X true B P, (structuralPower X true B Q).symm)

/-- The power of a pair uses the internal hom directly and the tensor dually. -/
noncomputable def feedbackPower (X : Family A H) (B : Type) (P Q : Alg A H true) :
    let C := (heapModel X).toModel.pow B (P, Q)
    let V := values A H true B
    Iso (C := Alg A H true) C.1 (homAlg V P) × Iso (C := Alg A H true) (tensorAlg V Q) C.2 :=
  (structuralPower X true B P, (structuralCopower X true B Q).symm)

end Silmaril.SSA.HeapLocal.Algebra
