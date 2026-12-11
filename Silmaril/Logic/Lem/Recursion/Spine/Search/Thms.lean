module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Search.First

/-! # Defined inputs and all clause-preserving completions of a search -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Searcher
open Core Pattern

variable {F : Fragment} {a k v : Ty 0} {I : TypeModel} {O : @Observations I} {M : @Model I F}
  (u : Searcher (O := O) M a k v) (δ : TyEnv 0) (q : Val δ k)

theorem candidate_iff (x : Val δ a) (y : Val δ v) :
    u.candidate δ q x = some y ↔ u.Hit δ x q y :=
  Proofs.candidate_iff u δ q x y

theorem scan_iff (xs : List (Val δ a)) (y : Val δ v) :
    u.scan δ xs q = some y ↔ u.Finds δ q xs y :=
  Proofs.scan_iff u δ q xs y

theorem domain_iff (xs : List (Val δ a)) :
    (∃ y, u.Finds δ q xs y) ↔ ∃ x ∈ xs, ∃ y, u.Hit δ x q y := by
  simp only [← scan_iff, ← candidate_iff, ← Option.isSome_iff_exists, scan, List.findSome?_isSome_iff]

/-- The winning row occurs before any other hit at this query. -/
theorem first_iff (xs : List (Val δ a)) (y : Val δ v) :
    u.Finds δ q xs y ↔ ∃ l x r, xs = l ++ x :: r ∧ u.Hit δ x q y ∧
      ∀ z ∈ l, ¬ ∃ b, u.Hit δ z q b := by
  rw [← scan_iff, scan, List.findSome?_eq_some_iff]
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, candidate_iff, not_exists]

theorem step_eq (x : Val δ a) (f : Val δ (.arr k v)) :
    u.step.value M δ x f q = (u.candidate δ q x).getD (f q) :=
  Proofs.step_eq u δ q x f

theorem cons_iff (f : Val δ (type a k v)) :
    (fun x xs => f (x :: xs)) = (fun x xs => u.step.value M δ x (f xs)) ↔ u.Equations δ f :=
  Proofs.cons_iff u δ f

theorem value (xs : List (Val δ a)) :
    u.body.value M δ xs q = (u.scan δ xs q).getD (v.denote δ).point :=
  Proofs.value u δ q xs

theorem returns (xs : List (Val δ a)) (y : Val δ v) :
    u.body.value M δ xs q = y ↔
      u.Finds δ q xs y ∨ ((¬ ∃ z, u.Finds δ q xs z) ∧ y = (v.denote δ).point) :=
  Proofs.returns u δ q xs y

theorem on_ctor (z : Val δ k) (y : Val δ v) (xs : List (Val δ a)) :
    u.body.value M δ (u.make.value M δ (z, y) :: xs) q =
      if (show Bool from u.guardTerm.value M δ q z) then y else u.body.value M δ xs q :=
  Proofs.on_ctor u δ q z y xs

/-- Exhaustion is unspecified by the source. Any total solution
must use the same fallback on all exhausted inputs at the same key. -/
theorem completion (f : Val δ (type a k v)) :
    u.Equations δ f ↔ ∀ xs r, f xs r = (u.scan δ xs r).getD (f [] r) :=
  Proofs.completion u δ f

theorem complete (fallback : Val δ k → Val δ v) :
    u.Equations δ (fun xs r => (u.scan δ xs r).getD (fallback r)) :=
  (u.completion δ _).mpr (by intros; rfl)

/-- The chosen point uniquely determines a solution. -/
theorem point_iff (f : Val δ (type a k v)) :
    f = u.body.value M δ ↔ u.Equations δ f ∧ ∀ r, f [] r = (v.denote δ).point :=
  Proofs.point_iff u δ f

end Silmaril.Logic.Lem.Recursion.Spine.Search.Searcher
