module

public import Silmaril.Logic.Institution.Solving.Nonhalting.Defs
public import Mathlib.Computability.RE
import Silmaril.Proofs.Logic.Institution.Solving.Nonhalting

@[expose] public section

namespace Silmaril.Logic.Institution.Solving.Nonhalting

open Nat.Partrec (Code)

/-- No total computable Boolean function decides satisfiability of these singletons. -/
theorem no_computable_sat_decider :
    ¬ ∃ f : Code → Bool, Computable f ∧ ∀ c, f c = true ↔ room.Satisfiable (sentences c) :=
  Proofs.Logic.Institution.Solving.Nonhalting.no_computable_sat_decider

/-- No total computable Boolean function decides refutability of these singletons. -/
theorem no_computable_unsat_decider :
    ¬ ∃ f : Code → Bool, Computable f ∧ ∀ c, f c = true ↔ room.Unsatisfiable (sentences c) :=
  Proofs.Logic.Institution.Solving.Nonhalting.no_computable_unsat_decider

/-- The checker accepts exactly when bounded evaluation agrees with the claimed output. -/
theorem checkRefutation_isSome_iff (c : Code) (w : HaltWitness) :
    (checkRefutation c w).isSome = true ↔ c.evaln w.fuel 0 = some w.output :=
  Proofs.Logic.Institution.Solving.Nonhalting.checkRefutation_isSome_iff c w

/-- The search succeeds exactly when bounded evaluation yields an output. -/
theorem refuteWithin_isSome_iff (c : Code) (fuel : Nat) :
    (refuteWithin c fuel).isSome = true ↔ (c.evaln fuel 0).isSome = true :=
  Proofs.Logic.Institution.Solving.Nonhalting.refuteWithin_isSome_iff c fuel

/-- A successful search certifies unsatisfiability of the original singleton. -/
theorem refuteWithin_sound {c : Code} {fuel : Nat}
    (h : (refuteWithin c fuel).isSome = true) : room.Unsatisfiable (sentences c) := by
  obtain ⟨output, found⟩ := Option.isSome_iff_exists.mp ((refuteWithin_isSome_iff c fuel).mp h)
  exact checker.sound (p := c) (e := ⟨fuel, output⟩) (beq_iff_eq.mpr found)

/-- Every refutable instance is certified at every sufficiently large fuel bound. -/
theorem refuteWithin_eventually {c : Code} (h : room.Unsatisfiable (sentences c)) :
    ∃ bound, ∀ fuel ≥ bound, (refuteWithin c fuel).isSome = true :=
  Proofs.Logic.Institution.Solving.Nonhalting.refuteWithin_eventually h

end Silmaril.Logic.Institution.Solving.Nonhalting
