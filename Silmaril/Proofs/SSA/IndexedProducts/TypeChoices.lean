module

public import Silmaril.SSA.IndexedProducts.TypeChoices

public section

namespace Silmaril.Proofs.SSA.IndexedProducts

open Silmaril.SSA.IndexedProducts Categorical CategoryTheory Limits

universe u

theorem proj_pack :
    ∀ {n} (A : Fin n → Type u) (i : Fin n) (x : Tuple A),
      proj PUnit Types.binaryProductCone A i (prodEquiv A x) = x i
  | 0, _, i, _ => i.elim0
  | 1, _, i, _ => by cases Fin.eq_zero i; rfl
  | _ + 2, A, i, x => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact proj_pack (Fin.tail A) j (Fin.tail x)

theorem inj_eq :
    ∀ {n} (A : Fin n → Type u) (i : Fin n) (x : A i),
      inj PEmpty Types.binaryCoproductCocone A i x = sumEquiv A ⟨i, x⟩
  | 0, _, i, _ => i.elim0
  | 1, _, i, _ => by cases Fin.eq_zero i; rfl
  | _ + 2, A, i, x => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (Sum.inr (α := A 0)) (inj_eq (Fin.tail A) j x)

end Silmaril.Proofs.SSA.IndexedProducts
