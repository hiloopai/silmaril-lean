module

public import Silmaril.SSA.WitnessCuts.Binary.Example.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Binary.Example

/-! # Two different comparisons of a recursive scheduler loop

New public tests for Neel Krishnaswami's record equation.
-/

public section
namespace SSA.WitnessCuts.Binary.Example
open Ref BasePreservation.Escape

/-- Use congruence to change the seed, then change the round. -/
theorem first (n : ℕ) : Path focus exit left right (entry n) :=
  Proofs.first n

/-- Use simulation to change the round, then change the seed.
The simulation allows all heaps on the right. -/
theorem second (n : ℕ) : Chain focus exit left right (entry n) :=
  Proofs.second n

theorem ghost_outside : ¬ Nonallocating ghost := Proofs.ghost_outside

/-- These are the two entry domains of `RecordBasis.Example.no_selector`. -/
theorem merged : Proven (.eqLab exit left right ((entry 0).meet (entry 1))) :=
  Proofs.merged

end SSA.WitnessCuts.Binary.Example
