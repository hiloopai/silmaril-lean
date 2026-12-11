module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Defs

/-! # The subset and union branches on characteristic sets -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Proofs
open Core
variable {D : TypeModel} (h : Carriers D) (t : Surface.Target) (δ : TyEnv 1)
local notation "a" => Ty.param 0

noncomputable section
variable (f : Val δ (set a) → Val δ (set a))

open Classical in
theorem branch_eq (k : Val δ (set a) → Val δ (set a)) (x : Set (Val δ a)) :
    decoded h δ (branch h t δ f k) x =
      if decoded h δ f x ⊆ x then x else decoded h δ k (decoded h δ f x ∪ x) := by
  let y := h.encode δ a x
  have test : included h δ (f y) y = true ↔ h.elts δ a (f y) ⊆ x := by
    exact (h.subset_iff δ (f y) y).trans (by rw [h.elts_encode])
  have add : (h.executable t none .union).get rfl δ (f y) y =
      h.encode δ a (h.elts δ a (f y) ∪ x) := by
    apply (carrier h δ).injective
    change h.elts δ a _ = h.elts δ a _
    rw [h.union_eq, h.elts_encode, h.elts_encode]
  change h.elts δ a (branch h t δ f k y) =
    if h.elts δ a (f y) ⊆ x then x else h.elts δ a (k (h.encode δ a (h.elts δ a (f y) ∪ x)))
  unfold branch
  simp only [test, add]
  split
  · exact h.elts_encode _ _ _
  · rfl

theorem decoded_inj : Function.Injective (decoded h δ) := by
  intro u v eq
  funext x
  simpa [decoded] using congrFun eq (carrier h δ x)

theorem bounded_iff (g : Nat → Val δ (set a) → Val δ (set a)) :
    (g 0 = id ∧ ∀ n, g (n+1) = branch h t δ f (g n)) ↔
    ∀ n, decoded h δ (g n) = bounded (decoded h δ f) n := by
  classical
  have id_eq : decoded h δ id = id := by funext x; simp [decoded]
  constructor
  · rintro ⟨z, r⟩ n
    induction n with
    | zero => rw [z, id_eq]; rfl
    | succ n ih => funext x; rw [r, branch_eq, ih, rows]
  · intro e
    refine ⟨decoded_inj h δ (by rw [e, id_eq]; rfl), fun n => decoded_inj h δ ?_⟩
    funext x; rw [e, branch_eq, e, rows]

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Proofs
