module

public import Silmaril.SSA.IndexedKrishnaswami.Rows
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RowProducts

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping

open _root_.SSA SSA.Indexed SSA.Indexed.Iter

variable {S : Sig} {Γ Ξ : Ctx S} {n m : Nat} (A : Fin n → S.Ty)
  {w : Fin m → Nat} (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem prod_ext {v v' : Tm S .pure Γ (Indexed.product.fold A)}
    (h : ∀ i, VEqv (get A i v) (get A i v')) : VEqv v v' :=
  pureProducts.ext A VEqv.symm h

theorem get_nestProd (v : Tm S .pure Γ (Indexed.product.fold A)) (i : Fin m) (j : Fin (w i)) :
    VEqv (get (row A e i) j (get (productRows A e) i (nestProd A e v))) (get A (e ⟨i, j⟩) v) :=
  get_group A w (fun i j => e ⟨i, j⟩) v i j

theorem get_flattenProd (v : Tm S .pure Γ (Indexed.product.fold (productRows A e))) (i : Fin m) (j : Fin (w i)) :
    VEqv (get A (e ⟨i, j⟩) (flattenProd A e v)) (get (row A e i) j (get (productRows A e) i v)) :=
  pureProducts.take_flatten A e v i j

theorem flatten_nestProd (v : Tm S .pure Γ (Indexed.product.fold A)) :
    VEqv (flattenProd A e (nestProd A e v)) v :=
  pureProducts.flatten_nest A e VEqv.symm v

theorem nest_flattenProd (v : Tm S .pure Γ (Indexed.product.fold (productRows A e))) :
    VEqv (nestProd A e (flattenProd A e v)) v :=
  pureProducts.nest_flatten A e VEqv.symm v

variable {C : S.Ty}

private theorem arms_congr : ∀ {l} (B : Fin l → S.Ty) (k r : ∀ i, Tm S .pure (B i :: Γ) C),
    (∀ i, VEqv (k i) (r i)) →
    VEqv (sum.pack (P := fun a => Tm S .pure (a :: Γ) C) (.abort (.var .z)) arms B k)
      (sum.pack (P := fun a => Tm S .pure (a :: Γ) C) (.abort (.var .z)) arms B r)
  | 0, _, _, _, _ => .refl _
  | 1, _, _, _, h => h 0
  | _ + 2, B, k, r, h => .case_congr (.refl _) ((h 0).ren _)
      ((arms_congr (fun i => B i.succ) (fun i => k i.succ) (fun i => r i.succ) (fun i => h i.succ)).ren _)

theorem cases_congr_pure {v v' : Tm S .pure Γ (sum.fold A)} (h : VEqv v v')
    {k r : ∀ i, Tm S .pure (A i :: Γ) C} (hr : ∀ i, VEqv (k i) (r i)) :
    VEqv (cases A v k) (cases A v' r) := by
  rcases n with _ | _ | n
  · exact .abort_congr h
  · exact .let_congr h (hr 0)
  · exact .case_congr h (hr 0)
      (arms_congr (fun i => A i.succ) (fun i => k i.succ) (fun i => r i.succ) (fun i => hr i.succ))

theorem sum_ext (k r : Tm S .pure (sum.fold A :: Γ) C)
    (h : ∀ i, VEqv (k.substTop (inj A i (.var .z))) (r.substTop (inj A i (.var .z))))
    (v : Tm S .pure Γ (sum.fold A)) : VEqv (k.subst₁ v) (r.subst₁ v) :=
  (cases_eta_pure A v k).symm.trans ((cases_congr_pure A (.refl v) h).trans (cases_eta_pure A v r))

private theorem nestArm_at (i : Fin m) (j : Fin (w i)) :
    nestArm (Γ := Γ) A e (e ⟨i, j⟩) = inj (sumRows A e) i (inj (row A e i) j (.var .z)) :=
  Equiv.piCongrLeft_apply_apply _ e _ ⟨i, j⟩

theorem nestSum_inj (i : Fin m) (j : Fin (w i)) (v : Tm S .pure Γ (row A e i j)) :
    VEqv (nestSum A e (inj A (e ⟨i, j⟩) v)) (inj (sumRows A e) i (inj (row A e i) j v)) := by
  have h := cases_inj_pure A (e ⟨i, j⟩) v (nestArm A e)
  simpa only [nestSum, nestArm_at, Tm.subst₁, inj_subst, Tm.subst, Subst.cons, Tm.up_pure] using h

theorem flattenSum_inj (i : Fin m) (j : Fin (w i)) (v : Tm S .pure Γ (row A e i j)) :
    VEqv (flattenSum A e (inj (sumRows A e) i (inj (row A e i) j v))) (inj A (e ⟨i, j⟩) v) := by
  unfold flattenSum
  refine (cases_inj_pure _ i _ _).trans ?_
  simp only [Tm.subst₁, cases_subst, inj_subst, Tm.subst, Subst.cons, Subst.lift, Tm.up_pure]
  refine (cases_inj_pure _ j _ _).trans ?_
  simp only [Tm.subst₁, inj_subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact .refl _

theorem nestSum_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (sum.fold A)) :
    (nestSum A e v).subst σ = nestSum A e (v.subst σ) := by
  simp only [nestSum, cases_subst]
  apply congrArg _ (funext fun a => ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective a
  simp only [nestArm_at, inj_subst, Tm.subst, Subst.lift, Tm.up_pure]

theorem flattenSum_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (sum.fold (sumRows A e))) :
    (flattenSum A e v).subst σ = flattenSum A e (v.subst σ) := by
  simp only [flattenSum, cases_subst, inj_subst, Tm.subst, Subst.lift, Tm.up_pure]

theorem nestSum_congr {v v' : Tm S .pure Γ (sum.fold A)} (h : VEqv v v') :
    VEqv (nestSum A e v) (nestSum A e v') :=
  cases_congr_pure A h (fun _ => .refl _)

theorem flattenSum_congr {v v' : Tm S .pure Γ (sum.fold (sumRows A e))} (h : VEqv v v') :
    VEqv (flattenSum A e v) (flattenSum A e v') :=
  cases_congr_pure (sumRows A e) h (fun _ => .refl _)

theorem flatten_nestSum (v : Tm S .pure Γ (sum.fold A)) :
    VEqv (flattenSum A e (nestSum A e v)) v := by
  have h := sum_ext A (flattenSum A e (nestSum A e (.var .z))) (.var .z) (v := v)
  simp only [Tm.subst₁, Tm.substTop, flattenSum_subst, nestSum_subst, Tm.subst, Subst.cons, Tm.up_pure] at h
  apply h
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  exact (flattenSum_congr A e (nestSum_inj A e i j _)).trans (flattenSum_inj A e i j _)

private theorem nest_flattenSum_row (i : Fin m) (v : Tm S .pure Γ (sumRows A e i)) :
    VEqv (nestSum A e (flattenSum A e (inj (sumRows A e) i v))) (inj (sumRows A e) i v) := by
  have h := sum_ext (row A e i) (nestSum A e (flattenSum A e (inj (sumRows A e) i (.var .z))))
    (inj (sumRows A e) i (.var .z)) (v := v)
  simp only [Tm.subst₁, Tm.substTop, flattenSum_subst, nestSum_subst, inj_subst, Tm.subst,
    Subst.cons, Tm.up_pure] at h
  exact h fun j => (nestSum_congr A e (flattenSum_inj A e i j _)).trans (nestSum_inj A e i j _)

theorem nest_flattenSum (v : Tm S .pure Γ (sum.fold (sumRows A e))) :
    VEqv (nestSum A e (flattenSum A e v)) v := by
  have h := sum_ext (sumRows A e) (nestSum A e (flattenSum A e (.var .z))) (.var .z) (v := v)
  simp only [Tm.subst₁, Tm.substTop, flattenSum_subst, nestSum_subst, Tm.subst, Subst.cons, Tm.up_pure] at h
  exact h fun i => nest_flattenSum_row A e i _

theorem nestProd_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (Indexed.product.fold A)) :
    (nestProd A e v).subst σ = nestProd A e (v.subst σ) := by
  change (tuple (productRows A e) (fun i => tuple (row A e i) (fun j => get A (e ⟨i, j⟩) v))).subst σ = _
  simp only [tuple_subst, get_subst]
  rfl

theorem flattenProd_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (Indexed.product.fold (productRows A e))) :
    (flattenProd A e v).subst σ = flattenProd A e (v.subst σ) := by
  simp only [flattenProd, Connective.flatten, tuple_subst]
  apply congrArg _ (funext fun a => ?_)
  obtain ⟨p, rfl⟩ := e.surjective a
  simp only [Equiv.piCongrLeft_apply_apply, get_subst]

theorem let_inverse {a b : S.Ty} (v : Tm S .imp Γ a)
    (f : Tm S .pure (a :: Γ) b) (g : Tm S .pure (b :: Γ) a)
    (h : VEqv (g.substTop f) (.var .z)) :
    Eqv (.let_ (.let_ v f.up) g.up) v := by
  refine (Eqv.let_assoc _ _ _).trans ((Eqv.let_congr (.refl v) ?_).trans (Eqv.let_eta v))
  refine (Eqv.let_pure_wk₁ f g.up).trans ?_
  rw [← Tm.up_substTop]
  simpa only [Tm.up] using Eqv.of_VEqv h

theorem flatten_nestProd_strict (v : Tm S .imp Γ (Indexed.product.fold A)) :
    Eqv (.let_ (.let_ v (nestProd A e (.var .z)).up) (flattenProd A e (.var .z)).up) v := by
  apply let_inverse
  simp only [Tm.substTop, flattenProd_subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact flatten_nestProd A e _

theorem nest_flattenProd_strict (v : Tm S .imp Γ (Indexed.product.fold (productRows A e))) :
    Eqv (.let_ (.let_ v (flattenProd A e (.var .z)).up) (nestProd A e (.var .z)).up) v := by
  apply let_inverse
  simp only [Tm.substTop, nestProd_subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact nest_flattenProd A e _

theorem flatten_nestSum_strict (v : Tm S .imp Γ (sum.fold A)) :
    Eqv (.let_ (.let_ v (nestSum A e (.var .z)).up) (flattenSum A e (.var .z)).up) v := by
  apply let_inverse
  simp only [Tm.substTop, flattenSum_subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact flatten_nestSum A e _

theorem nest_flattenSum_strict (v : Tm S .imp Γ (sum.fold (sumRows A e))) :
    Eqv (.let_ (.let_ v (flattenSum A e (.var .z)).up) (nestSum A e (.var .z)).up) v := by
  apply let_inverse
  simp only [Tm.substTop, nestSum_subst, Tm.subst, Subst.cons, Tm.up_pure]
  exact nest_flattenSum A e _

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping
