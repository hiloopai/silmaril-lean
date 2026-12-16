module

public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Structural powers and copowers in a braided closed category

If D is B copies of the tensor unit, then D ⊗ P is B copies of P
and the internal hom from D to Q is the B-indexed product of Q.
This includes empty and infinite parameter sets.
-/

@[expose] public section

namespace Silmaril.SSA.HigherEEC.Structural.Linear

open CategoryTheory Limits MonoidalCategory MonoidalClosed

universe u v w
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : Type w} {D : C}
  (s : B → (𝟙_ C ⟶ D)) {P Q : C}

def inject (P : C) (i : B) : P ⟶ D ⊗ P := (λ_ P).inv ≫ s i ▷ P

theorem inject_natural (f : P ⟶ Q) (i : B) :
    f ≫ inject s Q i = inject s P i ≫ D ◁ f := by
  rw [inject, inject, leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]

variable [MonoidalClosed C]

def evaluate (Q : C) (i : B) : (ihom D).obj Q ⟶ Q :=
  inject s _ i ≫ (ihom.ev D).app Q

theorem evaluate_comp (f : P ⟶ (ihom D).obj Q) (i : B) :
    f ≫ evaluate s Q i = inject s P i ≫ uncurry f := by
  rw [evaluate, ← Category.assoc, inject_natural, Category.assoc, uncurry_eq]

variable [BraidedCategory C] (h : IsColimit (Cofan.mk D s))

noncomputable def mapped (P : C) : IsColimit (Cofan.mk (D ⊗ P) (fun i => s i ▷ P)) :=
  isColimitCofanMkObjOfIsColimit (tensorRight P) _ _ h

/-- Supply one branch for each parameter. -/
noncomputable def dispatch (f : B → (P ⟶ Q)) : D ⊗ P ⟶ Q :=
  Cofan.IsColimit.desc (mapped s h P) (fun i => (λ_ P).hom ≫ f i)

theorem inject_dispatch (f : B → (P ⟶ Q)) (i : B) :
    inject s P i ≫ dispatch s h f = f i := by
  have k := Cofan.IsColimit.fac (mapped s h P) (fun j => (λ_ P).hom ≫ f j) i
  change s i ▷ P ≫ dispatch s h f = _ at k
  rw [inject, Category.assoc, k, Iso.inv_hom_id_assoc]

include h in
theorem inject_ext (f g : D ⊗ P ⟶ Q) (k : ∀ i, inject s P i ≫ f = inject s P i ≫ g) : f = g := by
  apply Cofan.IsColimit.hom_ext (mapped s h P) _ _
  intro i
  exact (cancel_epi (λ_ P).inv).mp ((Category.assoc _ _ _).symm.trans ((k i).trans (Category.assoc _ _ _)))

/-- A family of arrows carries precisely the information of one linear map. -/
noncomputable def branches (P Q : C) : (B → (P ⟶ Q)) ≃ (D ⊗ P ⟶ Q) where
  toFun := dispatch s h
  invFun f i := inject s P i ≫ f
  left_inv f := funext (inject_dispatch s h f)
  right_inv f := inject_ext s h _ f (inject_dispatch s h _)

noncomputable def tensorColimit (P : C) : IsColimit (Cofan.mk (D ⊗ P) (inject s P)) :=
  Cofan.IsColimit.mk _ (fun t => dispatch s h t.inj) (fun t => inject_dispatch s h t.inj)
    (fun t f k => inject_ext s h f _ (fun i => (k i).trans (inject_dispatch s h t.inj i).symm))

theorem curry_dispatch (f : B → (P ⟶ Q)) (i : B) :
    curry (dispatch s h f) ≫ evaluate s Q i = f i := by
  rw [evaluate_comp, uncurry_curry, inject_dispatch]

include h in
theorem evaluate_ext (f g : P ⟶ (ihom D).obj Q)
    (k : ∀ i, f ≫ evaluate s Q i = g ≫ evaluate s Q i) : f = g :=
  uncurry_injective (inject_ext s h _ _ fun i =>
    (evaluate_comp s f i).symm.trans ((k i).trans (evaluate_comp s g i)))

noncomputable def homLimit (Q : C) : IsLimit (Fan.mk ((ihom D).obj Q) (evaluate s Q)) :=
  Fan.IsLimit.mk _ (fun t => curry (dispatch s h t.proj)) (fun t => curry_dispatch s h t.proj)
    (fun t f k => evaluate_ext s h f _ (fun i => (k i).trans (curry_dispatch s h t.proj i).symm))

end Silmaril.SSA.HigherEEC.Structural.Linear
