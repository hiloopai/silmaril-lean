module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Mathematical.Defs
public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Ordered
import Silmaril.Proofs.Logic.Lem.Recursion.Iteration.Sets.Mathematical

/-! # Mathematical set iteration of the two named source symbols -/

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Core Library.Collections.Sets.Iteration
attribute [local irreducible] project value
variable (isa : Bool) (δ : TyEnv 1) (dm : Bool) (f : Carrier isa δ → Carrier isa δ)
variable (x y : Carrier isa δ)

/-- The imported subset and union discharge both observation laws. -/
theorem grows : (loop isa δ dm f).Grows (elements isa δ) (transform isa δ f) :=
  ⟨Proofs.stop_iff isa δ dm f, fun x _ => Proofs.update_eq isa δ dm f x⟩

theorem bounded_eq (n : Nat) :
    elements isa δ ((value isa .bounded).apply δ dm n f x) =
      bounded (transform isa δ f) n (elements isa δ x) :=
  Proofs.bounded_eq isa δ dm f x n

/-- Exact equality of partial graphs under the carrier equivalence, for arbitrary transformers. -/
theorem trace_eq :
    (loop isa δ dm f).Trace x y ↔ elements isa δ y ∈ unbounded (transform isa δ f) (elements isa δ x) :=
  Proofs.trace_eq isa δ dm f x y

theorem domain_eq :
    (loop isa δ dm f).Domain x ↔ (unbounded (transform isa δ f) (elements isa δ x)).Dom :=
  Proofs.domain_eq isa δ dm f x

/-- The standard mathematical profile chooses the empty set on divergence. -/
theorem unbounded_eq :
    elements isa δ ((value isa .unbounded).apply δ dm f x) =
      complete (transform isa δ f) ∅ (elements isa δ x) :=
  Proofs.unbounded_eq isa δ dm f x

/-- A finite bound on new elements certifies the particular source call. -/
theorem finite_trace (b : Set (δ 0).carrier) (fin : b.Finite)
    (inc : ∀ i, bounded (transform isa δ f) i (elements isa δ x) \ elements isa δ x ⊆ b) :
    (loop isa δ dm f).Trace x ((value isa .bounded).apply δ dm b.ncard f x) := by
  apply (trace_eq isa δ dm f x _).mpr
  rw [bounded_eq isa δ dm f x b.ncard]
  exact finite_growth _ _ b fin inc

/-- On the domain the monotone case yields the least closed extension of the seed. -/
theorem returns_least (mono : Monotone (transform isa δ f)) (dom : (loop isa δ dm f).Domain x) :
    elements isa δ ((value isa .unbounded).apply δ dm f x) =
      least ⟨transform isa δ f, mono⟩ (elements isa δ x) :=
  unbounded_lfp (F := ⟨transform isa δ f, mono⟩) (grows isa δ dm f) dom

/-- Rewrite the entire curried right side of the continuation, HOL4 and Isabelle theorems. -/
theorem expected_eq (k : Kind) : expected isa δ k = mathematical isa δ k :=
  Proofs.expected_eq isa δ k

theorem value_mathematical (k : Kind) : (value isa k).apply δ = mathematical isa δ k :=
  (value_eq isa δ k).trans (expected_eq isa δ k)

end Silmaril.Logic.Lem.Recursion.Iteration.Sets
