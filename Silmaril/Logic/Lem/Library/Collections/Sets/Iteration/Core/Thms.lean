module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Sets.Iteration.Core

/-! # Characterizing Core set recursion by decoded equations -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
open Core
variable {D : TypeModel} (h : Carriers D) (t : Surface.Target) (δ : TyEnv 1)
local notation "a" => Ty.param 0

noncomputable section
variable (f : Val δ (set a) → Val δ (set a))

theorem slots (r : Option (Indreln.Source.Adapter.Results D)) (off : Supply D) :
    h.mathematical t r off .subset = some h.subset ∧
    h.mathematical t r off .union = h.executable t none .union :=
  ⟨rfl, rfl⟩

open Classical in
theorem branch_eq (k : Val δ (set a) → Val δ (set a)) (x : Set (Val δ a)) :
    decoded h δ (branch h t δ f k) x =
      if decoded h δ f x ⊆ x then x else decoded h δ k (decoded h δ f x ∪ x) :=
  Proofs.branch_eq h t δ f k x

theorem decoded_inj : Function.Injective (decoded h δ) :=
  Proofs.decoded_inj h δ

theorem bounded_iff (g : Nat → Val δ (set a) → Val δ (set a)) :
    (g 0 = id ∧ ∀ n, g (n+1) = branch h t δ f (g n)) ↔
    ∀ n, decoded h δ (g n) = bounded (decoded h δ f) n :=
  Proofs.bounded_iff h t δ f g

open Classical in
theorem unbounded_iff (g : Val δ (set a) → Val δ (set a)) :
    g = branch h t δ f g ↔ ∀ x, decoded h δ g x =
      if decoded h δ f x ⊆ x then x else decoded h δ g (decoded h δ f x ∪ x) := by
  rw [← (decoded_inj h δ).eq_iff, funext_iff]
  simp only [branch_eq]

theorem on_domain (g : Val δ (set a) → Val δ (set a)) (eq : g = branch h t δ f g)
    (s y : Set (Val δ a)) (hy : y ∈ unbounded (decoded h δ f) s) :
    decoded h δ g s = y :=
  agrees _ _ _ ((unbounded_iff h t δ f g).mp eq) hy

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration
