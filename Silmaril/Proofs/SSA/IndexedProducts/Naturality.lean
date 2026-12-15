module

public import Silmaril.SSA.IndexedProducts.Values

public section

namespace Silmaril.Proofs.SSA.IndexedProducts

open Silmaril.SSA.IndexedProducts

universe u v

theorem fold_map {α : Type u} {β : Type v} (f : α → β)
    (z : α) (b : α → α → α) (c : β → β → β)
    (hb : ∀ a a', f (b a a') = c (f a) (f a')) :
    ∀ {n} (a : Fin n → α), f (fold z b a) = fold (f z) c (f ∘ a)
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, a => (hb _ _).trans (congrArg (c (f (a 0))) (fold_map f z b c hb (Fin.tail a)))

theorem prodEquiv_natural :
    ∀ {n} {A : Fin n → Type u} {B : Fin n → Type v} (f : ∀ i, A i → B i) (x : Tuple A),
      prodEquiv B (fun i => f i (x i)) = prodMap f (prodEquiv A x)
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | _ + 2, _, _, f, x =>
    congrArg (Prod.mk (f 0 (x 0))) (prodEquiv_natural (Fin.tail f) (Fin.tail x))

theorem sumEquiv_natural :
    ∀ {n} {A : Fin n → Type u} {B : Fin n → Type v} (f : ∀ i, A i → B i) (i : Fin n) (x : A i),
      sumEquiv B ⟨i, f i x⟩ = sumMap f (sumEquiv A ⟨i, x⟩)
  | 0, _, _, _, i, _ => i.elim0
  | 1, _, _, _, i, _ => by cases Fin.eq_zero i; rfl
  | _ + 2, _, B, f, i, x => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (Sum.inr (α := B 0)) (sumEquiv_natural (Fin.tail f) j x)

end Silmaril.Proofs.SSA.IndexedProducts
