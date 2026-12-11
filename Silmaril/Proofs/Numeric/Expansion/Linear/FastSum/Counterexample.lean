module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Defs
import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms

/-! A finite cancellation counterexample to the strong conclusion
of Theorem 13. The second emitted word is the final carry.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.FastSum

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear
open Silmaril.Numeric.Expansion.Integration.Packed (ops bands)
open Silmaril.Numeric.Expansion.Integration.Packed.Linear (fastCore?)

private def left : List Binary64 := [⟨0x3fe0000000000000#_⟩, ⟨0x4340000000000003#_⟩]
private def right : List Binary64 := [⟨0x3fe0000000000000#_⟩, ⟨0xc340000000000007#_⟩]
private def out : List Binary64 := [-1, ⟨0xc018000000000000#_⟩]

theorem counterexample :
    ∃ xs ys zs : List Binary64,
      xs.map ops.val = [1/2, 2^53 + 6] ∧ ys.map ops.val = [1/2, -(2^53 + 14)] ∧
      zs.map ops.val = [-1, -6] ∧
      Shape ops bands .nonadjacent xs ∧ Shape ops bands .nonadjacent ys ∧
      fastSumRaw? ops fastCore? xs ys = some zs ∧ Normal ops bands zs ∧
      ¬Shape ops bands .strong zs := by
  refine ⟨left, right, out, by decide +kernel, by decide +kernel, by decide +kernel,
    valid_iff.mp (by decide +kernel), valid_iff.mp (by decide +kernel),
    ?_, by decide +kernel, ?_⟩
  · simp only [fastSumRaw?, merge, left, right, List.cons_merge_cons, List.nil_merge,
      List.merge_right]
    decide +kernel
  · rw [← valid_iff]
    decide +kernel

end Silmaril.Proofs.Numeric.Expansion.Linear.FastSum
