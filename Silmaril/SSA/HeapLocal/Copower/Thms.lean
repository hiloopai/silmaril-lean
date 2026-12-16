module

public import Silmaril.SSA.HeapLocal.Copower.Defs

import Silmaril.Proofs.SSA.HeapLocal.Copower

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory Limits HigherEEC.Structural
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {B : Type} {P Q R : Alg A H b}

theorem valuesIso_literal (i : B) :
    Sigma.ι (fun _ : B => one A H b) i ≫ (valuesIso B).hom = literal i :=
  Proofs.valuesIso_literal i

theorem copowerIso_inject (P : Alg A H b) (i : B) :
    Sigma.ι (fun _ : B => P) i ≫ (copowerIso B P).hom = inject P i :=
  Proofs.copowerIso_inject P i

theorem inject_natural (f : P ⟶ Q) (i : B) :
    inject P i ≫ both (𝟙 (values A H b B)) f = f ≫ inject Q i :=
  Proofs.inject_natural f i

/-- Homomorphisms from a discrete parameter tensored with P are B-indexed families. -/
noncomputable def indexed (B : Type) (P Q : Alg A H b) :
    (tensorAlg (values A H b B) P ⟶ Q) ≃ (B → (P ⟶ Q)) where
  toFun f i := inject P i ≫ f
  invFun f := (copowerIso B P).inv ≫ Sigma.desc f
  left_inv f := by
    apply (cancel_epi (copowerIso B P).hom).mp
    rw [Iso.hom_inv_id_assoc]; exact Sigma.hom_ext _ _ fun i => by
      rw [Sigma.ι_comp_desc, ← Category.assoc, copowerIso_inject]
  right_inv f := funext fun i => by
    change inject P i ≫ (copowerIso B P).inv ≫ Sigma.desc f = f i
    rw [← copowerIso_inject, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc]

/-- Maps into the linear function space with a discrete domain. -/
noncomputable def sections (B : Type) (P Q : Alg A H b) :
    (P ⟶ homAlg (values A H b B) Q) ≃ (B → (P ⟶ Q)) :=
  (closedEquiv P _ Q).symm.trans
    ((braid P (values A H b B)).homFromEquiv.trans (indexed B P Q))

noncomputable def project (Q : Alg A H b) (i : B) : homAlg (values A H b B) Q ⟶ Q :=
  sections B _ Q (𝟙 _) i

end Silmaril.SSA.HeapLocal.Algebra
