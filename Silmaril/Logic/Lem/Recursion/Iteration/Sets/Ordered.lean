module

public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Thms
public import Silmaril.Logic.Lem.Recursion.Iteration.Ordered.Thms

/-! # Transfer observation laws to the two linked symbols -/

public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Sets
open Semantics.Domain.Parameterized
attribute [local irreducible] project value
variable {isa : Bool} {δ : Core.TyEnv 1} {dm : Bool} {f : Carrier isa δ → Carrier isa δ}
  {D : Type*} [CompleteLattice D] {v : Carrier isa δ → D} {F : D →o D}
  (law : (loop isa δ dm f).Grows v F)
include law

/-- Exact for a supplied budget, including zero. -/
theorem bounded_lfp_iff (n : Nat) (x : Carrier isa δ) :
    v ((value isa .bounded).apply δ dm n f x) = lfp (seeded F) (v x) ↔
      (loop isa δ dm f).stop ((value isa .bounded).apply δ dm n f x) = true := by
  rw [bounded_value]
  exact (law.hit_iff x n).symm

theorem domain_iff (x : Carrier isa δ) :
    (loop isa δ dm f).Domain x ↔ ∃ n : Nat, v ((value isa .bounded).apply δ dm n f x) = lfp (seeded F) (v x) := by
  simp only [bounded_value]
  exact law.domain_iff x

/-- The designated off-domain value need not be a fixed point. -/
theorem unbounded_lfp {x : Carrier isa δ} (dom : (loop isa δ dm f).Domain x) :
    v ((value isa .unbounded).apply δ dm f x) = lfp (seeded F) (v x) :=
  law.completion_lfp ((Loop.solves_iff ..).mp (unbounded_solves isa δ dm f)).1 dom

end Silmaril.Logic.Lem.Recursion.Iteration.Sets
