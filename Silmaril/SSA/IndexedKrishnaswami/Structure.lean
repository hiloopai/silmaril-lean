module

public import Silmaril.SSA.IndexedKrishnaswami.Laws
public import Silmaril.SSA.IndexedKrishnaswami.Retract

/-! # Erasure, regrouping and evaluation order -/

@[expose] public section

namespace SSA.Indexed

open Silmaril.SSA.IndexedProducts (fold_map)

variable {B : Type} {m n : Nat}

theorem erase_labels (A : Fin n → LTy B) :
    (labels.fold A).erase = sum.fold (fun i => (A i).erase) :=
  fold_map LTy.erase .top LTy.prod Ty.sum (fun _ _ => rfl) A

namespace EEC

open SSA.EEC (ofTy VTy RTy)

theorem ofTy_product (A : Fin n → Ty B) :
    ofTy (Indexed.product.fold A) = product.fold (fun i => ofTy (A i)) :=
  fold_map ofTy .unit Ty.prod VTy.prod (fun _ _ => rfl) A

theorem ofTy_sum (A : Fin n → Ty B) :
    ofTy (Indexed.sum.fold A) = sum.fold (fun i => ofTy (A i)) :=
  fold_map ofTy .zero Ty.sum VTy.sum (fun _ _ => rfl) A

theorem toC_labels (A : Fin n → SSA.EEC.LTy B) :
    (labels.fold A).toC = withs.fold (fun i => (A i).toC) :=
  fold_map SSA.EEC.LTy.toC .top SSA.EEC.LTy.with_ SSA.EEC.CTy.with_ (fun _ _ => rfl) A

theorem car_labels (A : Fin n → SSA.EEC.LTy B) :
    (labels.fold A).car = sum.fold (fun i => (A i).car) :=
  fold_map SSA.EEC.LTy.car .top SSA.EEC.LTy.with_ VTy.sum (fun _ _ => rfl) A

theorem toC_returns (A : Fin n → RTy B) :
    (returns.fold A).toC = oplus.fold (fun i => (A i).toC) :=
  fold_map RTy.toC .empty RTy.oplus SSA.EEC.CTy.oplus (fun _ _ => rfl) A

theorem car_returns (A : Fin n → RTy B) :
    (returns.fold A).car = sum.fold (fun i => (A i).car) :=
  fold_map RTy.car .empty RTy.oplus VTy.sum (fun _ _ => rfl) A

end EEC

namespace Iter

variable {S : Sig} {Γ : Ctx S} (A : Fin n → S.Ty)

/-- Reindex pure fields. For named fields use the specified enumeration
to translate names to positions. -/
def reindex (f : Fin m → Fin n) (v : Tm S .pure Γ (product.fold A)) :
    Tm S .pure Γ (product.fold (A ∘ f)) :=
  tuple _ (fun i => get A (f i) v)

theorem get_reindex (f : Fin m → Fin n) (v : Tm S .pure Γ (product.fold A)) (i : Fin m) :
    VEqv (get (A ∘ f) i (reindex A f v)) (get A (f i) v) :=
  get_tuple _ _ _

theorem reindex_id (v : Tm S .pure Γ (product.fold A)) : VEqv (reindex A id v) v :=
  tuple_get A v

theorem reindex_comp {k : Nat} (f : Fin m → Fin n) (g : Fin k → Fin m)
    (v : Tm S .pure Γ (product.fold A)) :
    VEqv (reindex (A ∘ f) g (reindex A f v)) (reindex A (f ∘ g) v) :=
  tuple_congr _ _ _ (fun i => get_reindex A f v (g i))

/-- Order the effects by the input family, then rearrange the resulting data.
Even a repeated or omitted index cannot copy or discard a computation. -/
def reindexAfter (f : Fin m → Fin n) (x : ∀ i, Tm S .imp Γ (A i)) :
    Tm S .imp Γ (product.fold (A ∘ f)) :=
  .let_ (tuple A x) (reindex A f (.var .z)).up

variable (w : Fin m → Nat) (f : ∀ i, Fin (w i) → Fin n)

/-- A ragged family of groups addressing fields of a flat input. -/
def groups : Fin m → S.Ty := fun i => product.fold (A ∘ f i)

def group (v : Tm S .pure Γ (product.fold A)) : Tm S .pure Γ (product.fold (groups A w f)) :=
  tuple _ (fun i => reindex A (f i) v)

theorem get_group (v : Tm S .pure Γ (product.fold A)) (i : Fin m) (j : Fin (w i)) :
    VEqv (get (A ∘ f i) j (get (groups A w f) i (group A w f v))) (get A (f i j) v) :=
  (get_congr _ _ (get_tuple _ _ _)).trans (get_reindex A (f i) v j)

end Iter

/-- Even a fixed, empty value context has distinct mixed terms with the
same expansion. Equating the raw grammars by expansion would be unsound. -/
theorem Expr.mixed_not_injective (S : Sig) :
    ¬ Function.Injective (expand : Expr .mixed S .pure [] .unit → Tm S .pure [] .unit) := by
  intro h
  cases h (a₁ := .tuple (.nullary (by decide)) Fin.elim0 (fun i => Fin.elim0 i))
    (a₂ := .tuple (.indexed (.inr rfl)) (n := 0) Fin.elim0 (fun i => Fin.elim0 i)) rfl

end SSA.Indexed
