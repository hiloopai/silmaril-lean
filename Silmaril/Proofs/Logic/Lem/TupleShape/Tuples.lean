module

public import Silmaril.Logic.Lem.TupleShape.Defs

public section
namespace Silmaril.Logic.Lem.TupleShape.Proofs
open Core
variable {n k : Nat}

private theorem wide {α : Type} (f : α → α) (pair : α → α → α) (x y z : α) (xs : List α)
    (nom : (Fin (x :: y :: z :: xs).length → α) → α) :
    rebuild pair (tupleHead (x :: y :: z :: xs).length) nom (fun i => f ((x :: y :: z :: xs).get i)) =
      nest pair (f x) ((y :: z :: xs).map f) := by
  have eq (ts : List α) : List.ofFn (fun i => f (ts.get i)) = ts.map f := by
    change List.ofFn (f ∘ ts.get) = _
    rw [← List.map_ofFn]
    exact congrArg (List.map f) List.ofFn_getElem
  simp only [rebuild, tupleHead, eq]
  simp [tagged, tupleHead, nest]

theorem lower_tuple (x y : Ty n) (xs : List (Ty n)) :
    lower (tuple (x :: y :: xs)) = nest Ty.prod (lower x) ((y :: xs).map lower) := by
  cases xs with
  | nil => rfl
  | cons z zs => exact wide lower Ty.prod x y z zs _

theorem symbolic_lower_tuple (x y : Numeric.Ty n k) (xs : List (Numeric.Ty n k)) :
    Symbolic.lower (Symbolic.tuple (x :: y :: xs)) =
      nest Numeric.Ty.prod (Symbolic.lower x) ((y :: xs).map Symbolic.lower) := by
  cases xs with
  | nil => rfl
  | cons z zs => exact wide Symbolic.lower Numeric.Ty.prod x y z zs _

private theorem all_get {α : Type} (as : List α) (P : α → Prop) :
    (∀ i : Fin as.length, P as[i.val]) ↔ ∀ x ∈ as, P x := by
  rw [List.forall_mem_iff_forall_getElem]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

theorem valid_tuple (xs : List (Ty n)) :
    Valid (tuple xs) ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Valid x := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [Valid, allowed, tuple, tagged, tupleHead]
  intro _ _ _; exact all_get zs Valid

theorem symbolic_valid_tuple (xs : List (Numeric.Ty n k)) :
    Symbolic.Valid (Symbolic.tuple xs) ↔ 2 ≤ xs.length ∧ ∀ x ∈ xs, Symbolic.Valid x := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    simp [Symbolic.Valid, Symbolic.allowed, Symbolic.tuple, tagged, tupleHead]
  intro _ _ _; exact all_get zs Symbolic.Valid

end Silmaril.Logic.Lem.TupleShape.Proofs
