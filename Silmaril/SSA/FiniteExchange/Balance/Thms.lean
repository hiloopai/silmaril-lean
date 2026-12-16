module

public import Silmaril.SSA.FiniteExchange.Balance.Defs
import Silmaril.Proofs.SSA.FiniteExchange.Clients

/-! Positive and negative tests of M8 in the same I3 model without I9.
New results on Neel Krishnaswami's sequential λ_lab. -/

public section
namespace SSA.FiniteExchange.Balance
open Ref PrimitiveExchange

/-- A single tick is total. -/
theorem once_typed : Der specs effects (.reg .tot exits once .top (grade .tick)) :=
  Proofs.once_typed

/-- Committing to a finite budget is total, with no uniform bound on choice. -/
theorem seal_typed : Der specs effects (.reg .tot exits commit .top (grade .seal)) :=
  Proofs.seal_typed

/-- The tick loop branches finitely from every balance. It can diverge at zero. -/
theorem loop_finiteOn (γ : model.env []) : FiniteOn model.M (loop.den γ) Set.univ :=
  Proofs.loop_finiteOn γ

/-- M8 with two finitely branching prefixes, one potentially divergent. -/
theorem loop_once : EqReg exits (forward loop once) (reverse loop once) inputs :=
  Proofs.loop_once

/-- M8 with two total prefixes, one with unbounded choice. -/
theorem once_seal : EqReg exits (forward once commit) (reverse once commit) inputs :=
  Proofs.once_seal

/-- Even the failed order pair of PrimitiveExchange satisfies the square
and ownership conditions. Separate choices of restriction per prefix fail. -/
theorem loop_seal (γ : model.env []) : Separated model.M (loop.den γ) (commit.den γ) Set.univ Set.univ :=
  Proofs.loop_seal γ

/-- Finite branching fails for seal, by the earlier separation and M8. -/
theorem seal_unbounded : ¬ FiniteOn model.M (commit.den PUnit.unit) Set.univ :=
  Proofs.seal_unbounded

/-- The pinned jump uses only the three predicates in Fx. This lets a
block with an exhale acquire the same grade as a real tick. -/
theorem debit_typed : Der specs effects (.reg .tot exits debit .top (grade .tick)) :=
  Proofs.debit_typed

/-- The two prefixes of the grade counterexample branch finitely in every frame. -/
theorem finite (γ : model.env []) :
    FiniteOn model.M (debit.den γ) Set.univ ∧ FiniteOn model.M (once.den γ) Set.univ :=
  Proofs.finite γ

/-- The apparent independent grades do not suffice. At two, debit followed
by tick finishes at one, whereas tick followed by debit can finish at zero. -/
theorem not_exchange : ¬ EqReg exits (forward debit once) (reverse debit once) inputs :=
  Proofs.not_exchange

/-- No separated primitive invariant for these two terms covers the preconditions. -/
theorem not_separated : ¬ (∀ γ, Separated model.M (debit.den γ) (once.den γ) Set.univ Set.univ) :=
  fun h => not_exchange (m8 equivariant noInvent w1 w2 specs_valid rules_valid
    debit_typed once_typed done_typed h (.inl ⟨rfl, rfl⟩))

end SSA.FiniteExchange.Balance
