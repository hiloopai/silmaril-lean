module

public import Silmaril.Calculi.PCF.Godel.Effective.Defs
import Silmaril.Proofs.Calculi.PCF.Godel.Effective

public section

namespace Silmaril.Calculi.PCF.Godel

open Nat.Partrec (Code)

/-- Translate a Mathlib program to an application of one fixed PCF term to its
code as a numeral. The numeric translation is computable and preserves and reflects halting. -/
theorem halting_reduces_to_pcf : (fun c : Code => (c.eval 0).Dom) ≤₀ NatHalts :=
  Proofs.Calculi.PCF.Godel.halting_reduces_to_pcf

/-- The same computable translation also reduces the halting complement. -/
theorem nonhalting_reduces_to_pcf :
    (fun c : Code => ¬ (c.eval 0).Dom) ≤₀ (fun n => ¬ NatHalts n) :=
  Proofs.Calculi.PCF.Godel.nonhalting_reduces_to_pcf

theorem natHalts_not_computable : ¬ ComputablePred NatHalts := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_reduces_to_pcf h)

theorem natHalts_complement_not_re : ¬ REPred (fun n => ¬ NatHalts n) :=
  Proofs.Calculi.PCF.Godel.natHalts_complement_not_re

end Silmaril.Calculi.PCF.Godel
