module

public import Silmaril.Logic.Lem.ToIsabelle.Defs

public section

namespace Silmaril.Logic.Lem.ToIsabelle.Proofs

open Core

variable {n : Nat} {X : List (Ty n)} {a : Ty n}

private theorem atom_wf (h : [a] ⊆ X) :
    (HOLLight.Ty.app (X.idxOf a) []).WellFormed (List.replicate X.length 0) := by
  have hi := List.idxOf_lt_length_iff.mpr (h (List.mem_singleton_self a))
  simp [HOLLight.Ty.WellFormed, HOLLight.Ty.WellFormedList, hi]

theorem ty_wf (h : atoms a ⊆ X) : (ty X a).WellFormed (List.replicate X.length 0) := by
  induction a with
  | bool => trivial
  | arr _ _ ih ik => exact ⟨ih (List.append_subset.mp h).1, ik (List.append_subset.mp h).2⟩
  | param | nat | list | prod | named => exact atom_wf h

theorem ty_scoped (X : List (Ty n)) (a : Ty n) : (ty X a).Scoped 0 := by
  induction a <;> simp [ty, HOLLight.Ty.Scoped, HOLLight.Ty.ScopedList, *]

private def readTy (X : List (Ty n)) : HOLLight.Ty → Option (Ty n)
  | .bool => some .bool
  | .arr a b => return .arr (← readTy X a) (← readTy X b)
  | .app i [] => X[i]?
  | _ => none

private theorem read_ty (h : atoms a ⊆ X) : readTy X (ty X a) = some a := by
  induction a with
  | bool => rfl
  | arr _ _ ih ik =>
    simp [ty, readTy, ih (List.append_subset.mp h).1, ik (List.append_subset.mp h).2]
  | param | nat | list | prod | named =>
    exact List.getElem?_idxOf (h (List.mem_singleton_self _))

theorem ty_inj {b : Ty n} (ha : atoms a ⊆ X) (hb : atoms b ⊆ X)
    (e : ty X a = ty X b) : a = b := by
  simpa [read_ty ha, read_ty hb] using congrArg (readTy X) e

variable (T : Core.TypeModel) (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0})

private theorem atom_carrier (h : [a] ⊆ X) :
    Val δ a = ((HOLLight.Ty.app (X.idxOf a) []).denote (typeModel T X δ) ρ).val := by
  simp [typeModel, List.getElem?_idxOf (h (List.mem_singleton_self a))]

theorem carrier_eq (h : atoms a ⊆ X) :
    Native T δ a = ((ty X a).denote (typeModel T X δ) ρ).val := by
  induction a with
  | bool => rfl
  | arr _ _ ih ik =>
    exact congr (congrArg (fun (α β : Type) => α → β) (ih (List.append_subset.mp h).1))
      (ik (List.append_subset.mp h).2)
  | param | nat | list | prod | named => exact atom_carrier T δ ρ h

end Silmaril.Logic.Lem.ToIsabelle.Proofs
