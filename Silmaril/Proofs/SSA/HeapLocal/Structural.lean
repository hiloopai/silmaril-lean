module

public import Silmaril.SSA.HeapLocal.Copower.Thms

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory Limits HigherEEC.Structural
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {B : Type} {P Q R : Alg A H b}

private theorem uncurry_natural (f : P ⟶ Q) (g : Q ⟶ homAlg (values A H b B) R) :
    (closedEquiv P _ R).symm (f ≫ g) =
      both f (𝟙 (values A H b B)) ≫ (closedEquiv Q _ R).symm g := by
  apply (closedEquiv P (values A H b B) R).injective
  rw [closed_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem sections_comp (f : P ⟶ Q) (g : Q ⟶ homAlg (values A H b B) R) (i : B) :
    sections B P R (f ≫ g) i = f ≫ sections B Q R g i := by
  let V := values A H b B
  change inject P i ≫ exchange V P ≫ (closedEquiv P V R).symm (f ≫ g) =
    f ≫ inject Q i ≫ exchange V Q ≫ (closedEquiv Q V R).symm g
  rw [uncurry_natural, ← Category.assoc (exchange V P), ← exchange_natural (𝟙 V),
    Category.assoc, ← Category.assoc (inject P i), inject_natural, Category.assoc]

end Silmaril.SSA.HeapLocal.Algebra.Proofs
