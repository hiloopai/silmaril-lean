module

import Silmaril.SSA.FiniteConsequence.Thms

/-! # Clients of the finite-premise comparison -/

namespace Silmaril.SSA.FiniteConsequence.Tests

open Silmaril.SSA.SameBaseConsequence Silmaril.SSA.CalculusInstitution Freeze

-- The signature has no extra symbols. The only premise is an ordinary open equation.
example : invariant.source = Orbit.signature := rfl
example : invariant.equation.judgment = ([Orbit.state], Orbit.reply) := rfl
example : rewrite.equation.judgment = ([], .unit) := rfl

example :
    (((Freyd.iter .imp).monadicIsos Type).room Orbit.signature).Entails {invariant} rewrite ∧
      ¬ (((Freyd.iter.{0,0,1} .imp).categoricalIsos Type).room Orbit.signature).Entails {invariant} rewrite :=
  separation

-- Dropping the side condition breaks the rewrite even for monads.
example : ¬ (Orbit.monadic Type).Entails ∅ rewrite := monadic_not_valid

-- Both operands can return the same value, but they are distinct effects.
example : (result.{0} current).ret = (result initial).ret :=
  funext fun .unit => (result_returns current).trans (result_returns initial).symm

example : result.{0} current ≠ result initial := fun h => current_large (h.symm ▸ initial_small)

-- The conditional failure survives normalization and erasure.
example :
    let R := (Freyd.program.{0,0,1}.categoricalIsos Type).room Orbit.signature
    R.Sat witness (invariant.translate toProgram.equation) ∧
      ¬ R.Sat witness (rewrite.translate toProgram.equation) :=
  ⟨(sat_program witness invariant).mpr witness_invariant,
    fun h => witness_fails ((sat_program witness rewrite).mp h)⟩

end Silmaril.SSA.FiniteConsequence.Tests
