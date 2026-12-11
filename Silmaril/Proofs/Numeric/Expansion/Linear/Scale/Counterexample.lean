module

public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
import Silmaril.Numeric.Expansion.Linear.Thms

/-! An adjacent one-bit input pair with opposite signs. The final
addition is exact and leaves a multi-bit carry adjacent to the preceding residual. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear

theorem strong_counterexample :
    ∃ (xs zs : List Binary64) (a : Binary64), Shape ops bands .strong xs ∧
      scaleRaw? ops Integration.Packed.Linear.fastCore? xs a = some zs ∧
      scaleRaw? fusedOps Integration.Packed.Linear.fastCore? xs a = some zs ∧
      ¬ Shape ops bands .strong zs := by
  refine ⟨[0.359375, 1, -2], [0.203125, 1, -5770237022568446], 9007199254740987,
    valid_iff.mp (by decide +kernel), by decide +kernel, by decide +kernel, ?_⟩
  rw [← valid_iff]
  decide +kernel

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
