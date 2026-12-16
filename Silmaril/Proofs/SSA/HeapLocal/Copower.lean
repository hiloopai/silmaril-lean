module

public import Silmaril.SSA.HeapLocal.Copower.Defs

public section

namespace Silmaril.SSA.HeapLocal.Algebra.Proofs

open _root_.SSA HeapSlice CategoryTheory Limits HigherEEC.Structural
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {B : Type} {P Q R : Alg A H b}

theorem valuesIso_literal (i : B) :
    Sigma.ι (fun _ : B => one A H b) i ≫ (valuesIso B).hom = literal i := by
  unfold valuesIso literal
  rw [Iso.trans_hom, ← Category.assoc, freeCopies_slot, Functor.mapIso_hom, Functor.map_comp]

theorem copowerIso_inject (P : Alg A H b) (i : B) :
    Sigma.ι (fun _ : B => P) i ≫ (copowerIso B P).hom = inject P i := by
  let F := tensorWith P
  let g := fun _ : B => one A H b
  let e := fun _ : B => (leftUnit P).symm
  change Sigma.ι _ i ≫ (Sigma.mapIso e).hom ≫ sigmaComparison F g ≫ F.map (valuesIso B).hom = _
  erw [Sigma.ι_mapIso_hom_assoc, ι_comp_sigmaComparison_assoc F g i, ← Functor.map_comp, valuesIso_literal]
  rfl

theorem inject_natural (f : P ⟶ Q) (i : B) :
    inject P i ≫ both (𝟙 (values A H b B)) f = f ≫ inject Q i := by
  have h : (leftUnit P).inv ≫ both (𝟙 (one A H b)) f = f ≫ (leftUnit Q).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← left_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold inject
  rw [← Category.assoc f, ← h, Category.assoc, Category.assoc, both_comp, both_comp,
    Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]

end Silmaril.SSA.HeapLocal.Algebra.Proofs
