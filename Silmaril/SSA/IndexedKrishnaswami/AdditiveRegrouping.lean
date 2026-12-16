module

public import Silmaril.SSA.IndexedKrishnaswami.AdditiveRows
import Silmaril.Proofs.SSA.IndexedKrishnaswami.RowProducts

/-! # Projection and round trips for regrouped labels, EEC† values and computations -/

public section

namespace SSA.Indexed

open Silmaril.Proofs.SSA.IndexedKrishnaswami
open SSA.EEC (Val Cmp VEq CEq)

variable {S : Sig} {Γ : Ctx S} {L : S.LTy} {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S}
  {n m : Nat} {w : Fin m → Nat}

namespace Lab

variable (A : Fin n → S.LTy) (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem get_nest (v : Lbl S Γ L (labels.fold A)) (i : Fin m) (j : Fin (w i)) :
    LEqv (get (fun k => A (e ⟨i, k⟩)) j (get (labels.rows A e) i (nest A e v)))
      (get A (e ⟨i, j⟩) v) :=
  labProducts.take_nest A e v i j

theorem get_flatten (v : Lbl S Γ L (labels.fold (labels.rows A e))) (i : Fin m) (j : Fin (w i)) :
    LEqv (get A (e ⟨i, j⟩) (flatten A e v))
      (get (fun k => A (e ⟨i, k⟩)) j (get (labels.rows A e) i v)) :=
  labProducts.take_flatten A e v i j

theorem flatten_nest (v : Lbl S Γ L (labels.fold A)) :
    LEqv (flatten A e (nest A e v)) v :=
  labProducts.flatten_nest A e LEqv.symm v

theorem nest_flatten (v : Lbl S Γ L (labels.fold (labels.rows A e))) :
    LEqv (nest A e (flatten A e v)) v :=
  labProducts.nest_flatten A e LEqv.symm v

end Lab

namespace EEC

variable (U : SSA.EEC.Side S) (A : Fin n → SSA.EEC.VTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem get_nestProd (v : Val S Ξ (product.fold A)) (i : Fin m) (j : Fin (w i)) :
    VEq U (get (fun k => A (e ⟨i, k⟩)) j (get (product.rows A e) i (nestProd A e v)))
      (get A (e ⟨i, j⟩) v) :=
  (valProducts U).take_nest A e v i j

theorem get_flattenProd (v : Val S Ξ (product.fold (product.rows A e))) (i : Fin m) (j : Fin (w i)) :
    VEq U (get A (e ⟨i, j⟩) (flattenProd A e v))
      (get (fun k => A (e ⟨i, k⟩)) j (get (product.rows A e) i v)) :=
  (valProducts U).take_flatten A e v i j

theorem flatten_nestProd (v : Val S Ξ (product.fold A)) :
    VEq U (flattenProd A e (nestProd A e v)) v :=
  (valProducts U).flatten_nest A e VEq.symm v

theorem nest_flattenProd (v : Val S Ξ (product.fold (product.rows A e))) :
    VEq U (nestProd A e (flattenProd A e v)) v :=
  (valProducts U).nest_flatten A e VEq.symm v

end EEC

namespace EEC

variable (U : SSA.EEC.Side S) (A : Fin n → SSA.EEC.CTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

theorem proj_nestRecord (v : Cmp S Ξ Δ (withs.fold A)) (i : Fin m) (j : Fin (w i)) :
    CEq U (proj (fun k => A (e ⟨i, k⟩)) j (proj (withs.rows A e) i (nestRecord A e v)))
      (proj A (e ⟨i, j⟩) v) :=
  (compProducts U).take_nest A e v i j

theorem proj_flattenRecord (v : Cmp S Ξ Δ (withs.fold (withs.rows A e))) (i : Fin m) (j : Fin (w i)) :
    CEq U (proj A (e ⟨i, j⟩) (flattenRecord A e v))
      (proj (fun k => A (e ⟨i, k⟩)) j (proj (withs.rows A e) i v)) :=
  (compProducts U).take_flatten A e v i j

theorem flatten_nestRecord (v : Cmp S Ξ Δ (withs.fold A)) :
    CEq U (flattenRecord A e (nestRecord A e v)) v :=
  (compProducts U).flatten_nest A e CEq.symm v

theorem nest_flattenRecord (v : Cmp S Ξ Δ (withs.fold (withs.rows A e))) :
    CEq U (nestRecord A e (flattenRecord A e v)) v :=
  (compProducts U).nest_flatten A e CEq.symm v

end EEC
end SSA.Indexed
