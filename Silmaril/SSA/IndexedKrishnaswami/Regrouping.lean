module

public import Silmaril.SSA.IndexedKrishnaswami.Rows
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping

/-!
# Two-sided regrouping of pure fields and strict results

Equality means derivability in Neel Krishnaswami's calculi. The strict
round trips bind the input before either change of representation.
-/

public section

namespace SSA.Indexed.Iter

variable {S : Sig} {Γ Ξ : Ctx S} {n m : Nat} (A : Fin n → S.Ty)
  {w : Fin m → Nat} (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem prod_ext {v v' : Tm S .pure Γ (product.fold A)}
    (h : ∀ i, VEqv (get A i v) (get A i v')) : VEqv v v' :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.prod_ext A h

theorem get_nestProd (v : Tm S .pure Γ (product.fold A)) (i : Fin m) (j : Fin (w i)) :
    VEqv (get (row A e i) j (get (productRows A e) i (nestProd A e v))) (get A (e ⟨i, j⟩) v) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.get_nestProd A e v i j

theorem get_flattenProd (v : Tm S .pure Γ (product.fold (productRows A e))) (i : Fin m) (j : Fin (w i)) :
    VEqv (get A (e ⟨i, j⟩) (flattenProd A e v)) (get (row A e i) j (get (productRows A e) i v)) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.get_flattenProd A e v i j

theorem flatten_nestProd (v : Tm S .pure Γ (product.fold A)) :
    VEqv (flattenProd A e (nestProd A e v)) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flatten_nestProd A e v

theorem nest_flattenProd (v : Tm S .pure Γ (product.fold (productRows A e))) :
    VEqv (nestProd A e (flattenProd A e v)) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nest_flattenProd A e v

variable {C : S.Ty}

theorem cases_congr_pure {v v' : Tm S .pure Γ (sum.fold A)} (h : VEqv v v')
    {k r : ∀ i, Tm S .pure (A i :: Γ) C} (hr : ∀ i, VEqv (k i) (r i)) :
    VEqv (cases A v k) (cases A v' r) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.cases_congr_pure A h hr

theorem sum_ext (k r : Tm S .pure (sum.fold A :: Γ) C)
    (h : ∀ i, VEqv (k.substTop (inj A i (.var .z))) (r.substTop (inj A i (.var .z))))
    (v : Tm S .pure Γ (sum.fold A)) : VEqv (k.subst₁ v) (r.subst₁ v) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.sum_ext A k r h v

theorem nestSum_inj (i : Fin m) (j : Fin (w i)) (v : Tm S .pure Γ (row A e i j)) :
    VEqv (nestSum A e (inj A (e ⟨i, j⟩) v)) (inj (sumRows A e) i (inj (row A e i) j v)) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nestSum_inj A e i j v

theorem flattenSum_inj (i : Fin m) (j : Fin (w i)) (v : Tm S .pure Γ (row A e i j)) :
    VEqv (flattenSum A e (inj (sumRows A e) i (inj (row A e i) j v))) (inj A (e ⟨i, j⟩) v) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flattenSum_inj A e i j v

theorem nestSum_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (sum.fold A)) :
    (nestSum A e v).subst σ = nestSum A e (v.subst σ) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nestSum_subst A e σ v

theorem flattenSum_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (sum.fold (sumRows A e))) :
    (flattenSum A e v).subst σ = flattenSum A e (v.subst σ) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flattenSum_subst A e σ v

theorem nestSum_congr {v v' : Tm S .pure Γ (sum.fold A)} (h : VEqv v v') :
    VEqv (nestSum A e v) (nestSum A e v') :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nestSum_congr A e h

theorem flattenSum_congr {v v' : Tm S .pure Γ (sum.fold (sumRows A e))} (h : VEqv v v') :
    VEqv (flattenSum A e v) (flattenSum A e v') :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flattenSum_congr A e h

theorem flatten_nestSum (v : Tm S .pure Γ (sum.fold A)) :
    VEqv (flattenSum A e (nestSum A e v)) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flatten_nestSum A e v

theorem nest_flattenSum (v : Tm S .pure Γ (sum.fold (sumRows A e))) :
    VEqv (nestSum A e (flattenSum A e v)) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nest_flattenSum A e v

theorem nestProd_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (product.fold A)) :
    (nestProd A e v).subst σ = nestProd A e (v.subst σ) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nestProd_subst A e σ v

theorem flattenProd_subst (σ : Subst Γ Ξ) (v : Tm S .pure Γ (product.fold (productRows A e))) :
    (flattenProd A e v).subst σ = flattenProd A e (v.subst σ) :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flattenProd_subst A e σ v

theorem let_inverse {a b : S.Ty} (v : Tm S .imp Γ a)
    (f : Tm S .pure (a :: Γ) b) (g : Tm S .pure (b :: Γ) a)
    (h : VEqv (g.substTop f) (.var .z)) :
    Eqv (.let_ (.let_ v f.up) g.up) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.let_inverse v f g h

theorem flatten_nestProd_strict (v : Tm S .imp Γ (product.fold A)) :
    Eqv (.let_ (.let_ v (nestProd A e (.var .z)).up) (flattenProd A e (.var .z)).up) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flatten_nestProd_strict A e v

theorem nest_flattenProd_strict (v : Tm S .imp Γ (product.fold (productRows A e))) :
    Eqv (.let_ (.let_ v (flattenProd A e (.var .z)).up) (nestProd A e (.var .z)).up) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nest_flattenProd_strict A e v

theorem flatten_nestSum_strict (v : Tm S .imp Γ (sum.fold A)) :
    Eqv (.let_ (.let_ v (nestSum A e (.var .z)).up) (flattenSum A e (.var .z)).up) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.flatten_nestSum_strict A e v

theorem nest_flattenSum_strict (v : Tm S .imp Γ (sum.fold (sumRows A e))) :
    Eqv (.let_ (.let_ v (flattenSum A e (.var .z)).up) (nestSum A e (.var .z)).up) v :=
  Silmaril.Proofs.SSA.IndexedKrishnaswami.Regrouping.nest_flattenSum_strict A e v

end SSA.Indexed.Iter
