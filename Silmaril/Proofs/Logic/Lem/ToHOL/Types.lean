module

public import Silmaril.Logic.Lem.ToHOL.Types.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core

variable {n : Nat} {xs : List (Ty n)} {a : Ty n}

private theorem atom_wf (h : a ∈ xs) :
    (HOLLight.Ty.app (xs.idxOf a) []).WellFormed (ops xs) := by
  exact ⟨by rw [ops, List.getElem?_map, List.getElem?_idxOf h]; rfl, trivial⟩

theorem wellFormed (h : Covers xs a) : (ty xs a).WellFormed (ops xs) := by
  induction a with
  | bool | nat => trivial
  | arr _ _ ia ib => exact ⟨ia (covers_arr.mp h).1, ib (covers_arr.mp h).2⟩
  | _ => exact atom_wf (h (List.mem_singleton_self _))

private def recover (xs : List (Ty n)) : HOLLight.Ty → Ty n
  | .bool => .bool
  | .ind => .nat
  | .arr a b => .arr (recover xs a) (recover xs b)
  | .app k _ => xs[k]?.getD .bool
  | .var _ => .bool

private theorem recover_atom (h : a ∈ xs) : recover xs (.app (xs.idxOf a) []) = a := by
  simp [recover, List.getElem?_idxOf h]

private theorem recover_ty (h : Covers xs a) : recover xs (ty xs a) = a := by
  induction a with
  | bool | nat => rfl
  | arr _ _ ia ib => exact congrArg₂ Ty.arr (ia (covers_arr.mp h).1) (ib (covers_arr.mp h).2)
  | _ => exact recover_atom (h (List.mem_singleton_self _))

theorem ty_inj {b : Ty n} (ha : Covers xs a) (hb : Covers xs b) (e : ty xs a = ty xs b) :
    a = b :=
  (recover_ty ha).symm.trans ((congrArg (recover xs) e).trans (recover_ty hb))

variable (tm : TypeModel)

private theorem atom_carrier (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : a ∈ xs) :
    ((HOLLight.Ty.app (xs.idxOf a) []).denote (typeModel tm xs δ) ρ).val = Val δ a := by
  simp [typeModel, List.getElem?_idxOf h]

theorem carrier (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (h : Covers xs a) :
    ((ty xs a).denote (typeModel tm xs δ) ρ).val = Rep tm δ a := by
  induction a with
  | bool | nat => rfl
  | arr _ _ ia ib =>
    exact congr (congrArg (fun (X Y : Type) => X → Y) (ia (covers_arr.mp h).1))
      (ib (covers_arr.mp h).2)
  | _ => exact atom_carrier tm δ ρ (h (List.mem_singleton_self _))

end Silmaril.Logic.Lem.ToHOL.Proofs
