module

public import Silmaril.SSA.FiniteConsequence.Example
public import Silmaril.SSA.FiniteConsequence.Monadic
public import Silmaril.SSA.CalculusInstitution.KleisliImageTheory
import Silmaril.Proofs.SSA.FiniteConsequence.Witness

/-! # One premise suffices to separate consequence on Set -/

@[expose] public section

namespace Silmaril.SSA.FiniteConsequence.Freeze

open _root_.SSA Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

universe u

theorem witness_invariant : (categorical (Type u)).Sat witness invariant :=
  Silmaril.Proofs.SSA.FiniteConsequence.witness_invariant

/-- Every natural number can be visited. Thus the ideal component
observes exactly whether the range of the chosen argument is finite. -/
theorem small_iff (x : Argument) :
    (result.{u} x).small Set.univ ↔
      (Set.range (witness.interp.interpP x : PUnit.{u+1} × Count.{u} → Count.{u})).Finite :=
  Silmaril.Proofs.SSA.FiniteConsequence.small_iff x

theorem current_large : ¬ (result.{u} current).small Set.univ :=
  Silmaril.Proofs.SSA.FiniteConsequence.current_large

theorem initial_small : (result.{u} initial).small Set.univ :=
  Silmaril.Proofs.SSA.FiniteConsequence.initial_small

/-- Even the complete relation of possible returns agrees. -/
theorem result_returns (x : Argument) : (result.{u} x).ret .unit = Set.univ :=
  Silmaril.Proofs.SSA.FiniteConsequence.result_returns x

theorem witness_fails : ¬ (categorical (Type u)).Sat witness rewrite :=
  fun h => current_large ((show result current = result initial from h).symm ▸ initial_small)

theorem categorical_not_entails : ¬ (categorical (Type u)).Entails {invariant} rewrite :=
  fun e => witness_fails (e witness (fun _ h => (Set.mem_singleton_iff.mp h).symm ▸ witness_invariant))

/-- A finite-premise difference at the exact signature of the countable example. -/
theorem separation :
    (monadic (Type u)).Entails {invariant} rewrite ∧
      ¬ (categorical (Type u)).Entails {invariant} rewrite :=
  ⟨monadic_entails, categorical_not_entails⟩

theorem not_representable : ¬ Representable ideals.{u}.toIndexedFreyd :=
  fun r => witness_fails (rewrite_of_along witness.interp (along_of_invariant witness.interp r.choose
    witness_invariant))

/-- Forget the additional effect. The constant nondeterministic step
can be interpreted in a strong Elgot monad. -/
def allReplies : Categorical (Type u) signature :=
  ⟨TypeModel.rel, standard TypeModel.rel (fun _ => Set.univ)⟩

theorem allReplies_invariant : (categorical (Type u)).Sat allReplies invariant := by
  apply (sat_invariant allReplies.interp).mpr
  rw [call_eval, call_eval]
  rfl

theorem monadic_satisfiable : ∃ M, (monadic (Type u)).Sat M invariant :=
  ⟨realize allReplies rel_representable.choose,
    (sat_realize (iter_invariant (Type u) .imp) allReplies _ _).mpr allReplies_invariant⟩

end Silmaril.SSA.FiniteConsequence.Freeze
