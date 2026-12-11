module

public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked.Defs
import Silmaril.Proofs.Logic.Lem.Library.Collections.Sets.Iteration.Linked

/-! # The mathematical meaning of both linked Set iterations -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked
open Core Recursion.Iteration.Sets
open scoped Shallow
noncomputable section
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)

theorem transform_view (x : Carrier isa δ) :
    transform isa δ f (view isa δ x) = view isa δ (f x) :=
  Proofs.transform_view isa δ f x

/-- The observation hypotheses of the generic ordered recursion theorems. -/
theorem grows : (loop isa δ dm f).Grows (view isa δ) (transform isa δ f) :=
  Proofs.grows isa δ dm f

/-- Both linked equations determine iteration, even at zero fuel. -/
theorem bounded_eq (n : Nat) :
    decoded (carriers isa) δ ((value isa .bounded).apply δ dm n f) = bounded (transform isa δ f) n :=
  Proofs.bounded_eq isa δ dm f n

theorem bounded_view (n : Nat) (x : Carrier isa δ) :
    view isa δ ((value isa .bounded).apply δ dm n f x) = bounded (transform isa δ f) n (view isa δ x) :=
  Proofs.bounded_view isa δ dm f n x

/-- A finite source trace agrees in both directions with partial iteration. -/
theorem trace (x y : Carrier isa δ) :
    (loop isa δ dm f).Trace x y ↔ view isa δ y ∈ unbounded (transform isa δ f) (view isa δ x) :=
  Proofs.trace isa δ dm f x y

theorem termination (x : Carrier isa δ) :
    (loop isa δ dm f).Domain x ↔ (unbounded (transform isa δ f) (view isa δ x)).Dom :=
  Proofs.termination isa δ dm f x

/-- The equation fixes the value on the domain. Standard supplies a uniform value elsewhere. -/
theorem unbounded_view (x : Carrier isa δ) :
    view isa δ ((value isa .unbounded).apply δ dm f x) =
      complete (transform isa δ f) (view isa δ (fallback isa δ)) (view isa δ x) :=
  Proofs.unbounded_view isa δ dm f x

/-- In the actual profile the carrier point represents the empty set. -/
theorem fallback_view : view isa δ (fallback isa δ) = ∅ :=
  Proofs.fallback_view isa δ

theorem on_return (x : Carrier isa δ) (y : Set (δ 0).carrier)
    (hy : y ∈ unbounded (transform isa δ f) (view isa δ x)) :
    (loop isa δ dm f).Domain x ∧ view isa δ ((value isa .unbounded).apply δ dm f x) = y :=
  Proofs.on_return isa δ dm f x y hy

/-- It suffices to bound the new elements at every stage. The seed may be infinite. -/
theorem finite (x : Carrier isa δ) (b : Set (δ 0).carrier) (fin : b.Finite)
    (inc : ∀ i, bounded (transform isa δ f) i (view isa δ x) \ view isa δ x ⊆ b) :
    (loop isa δ dm f).Domain x ∧
    (value isa .unbounded).apply δ dm f x = (value isa .bounded).apply δ dm b.ncard f x :=
  Proofs.finite isa δ dm f x b fin inc

/-- Leastness needs monotonicity and a successful run. -/
theorem least_result (mono : Monotone (transform isa δ f)) (x : Carrier isa δ)
    (dom : (loop isa δ dm f).Domain x) :
    view isa δ ((value isa .unbounded).apply δ dm f x) = least ⟨transform isa δ f, mono⟩ (view isa δ x) :=
  Proofs.least_result isa δ dm f mono x dom

/-- On the domain, the Isabelle seed result agrees exactly for a closed seed. -/
theorem agrees_seed (x : Carrier isa δ) (dom : (loop isa δ dm f).Domain x) :
    (value isa .unbounded).apply δ dm f x = x ↔ view isa δ (f x) ⊆ view isa δ x :=
  Proofs.agrees_seed isa δ dm f x dom

/-- Off the domain, agreement with the seed can be accidental. -/
theorem seed_iff (x : Carrier isa δ) :
    (value isa .unbounded).apply δ dm f x = x ↔ view isa δ (f x) ⊆ view isa δ x ∨
      (¬ (loop isa δ dm f).Domain x ∧ view isa δ x = ∅) :=
  Proofs.seed_iff isa δ dm f x

end
end Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Linked
