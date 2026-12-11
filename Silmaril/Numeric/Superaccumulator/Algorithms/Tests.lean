module

import Silmaril.Numeric.Superaccumulator.Algorithms.Thms

/-! End-to-end kernel comparisons of independent block kernels and integer delivery. -/

namespace Silmaril.Numeric.Superaccumulator.Algorithms

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def big : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def pz : Binary64 := ⟨0#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nan : Binary64 := ⟨0x7ff8000000000000#_⟩

-- The two-level batch wraps while adding the two negative words.
private def specialized : Plan .binary64 .sum :=
  .join (.block .twoLevel [-big, -big])
    (.join (.block .overlap [big, big]) (.block .buffered [tiny]))

private def general : Plan .binary64 .sum :=
  .join (.join (.block .dense [big]) (.block .binned [big, -big]))
    (.block (.chunked 32 66) [tiny, -big])

private theorem sixKernels :
    specialized.run? = general.run? ∧
    specialized.finish? rn = some ⟨tiny, {}⟩ ∧
    general.finish? rn = some (Binary.deliver .binary64 rn
      (reference rn (specialized.inputs.map scalarSpec))) := by decide +kernel

-- Neither oversized product can be rounded independently. Only the residual is tiny.
private def dots : Plan .binary64 .dot :=
  .join (.block .binned [(big, big)])
    (.join (.block .dense [(tiny, tiny)]) (.block (.chunked 32 132) [(-big, big)]))

private def reordered : Plan .binary64 .dot :=
  .join (.block .binned [(-big, big), (tiny, tiny)]) (.block .dense [(big, big)])

private theorem productResidual :
    dots.run? = reordered.run? ∧
    dots.finish? .towardPositive = some ⟨tiny, { underflow := true, inexact := true }⟩ ∧
    reordered.finish? .towardPositive = some (Binary.deliver .binary64 .towardPositive
      (reference .towardPositive (dots.inputs.map productSpec))) := by decide +kernel

private def tie : Plan .binary16 .sum :=
  .join (.block (.chunked 16 2) [⟨0x3c00#_⟩]) (.block .binned [⟨0x1000#_⟩])

private theorem ties :
    tie.finish? rn = some ⟨⟨0x3c00#_⟩, { inexact := true }⟩ ∧
    tie.finish? .nearestTiesToAway = some ⟨⟨0x3c01#_⟩, { inexact := true }⟩ := by decide +kernel

private def high : Plan .binary64 .sum :=
  .join (.block .twoLevel [big]) (.block .binned [big])

private theorem overflow :
    high.finish? .towardZero = some ⟨big, { overflow := true, inexact := true }⟩ := by decide +kernel

private def cancel : Plan .binary64 .sum :=
  .join (.block .overlap [-tiny]) (.block .dense [tiny])

private theorem zeroSigns :
    cancel.finish? rn = some ⟨pz, {}⟩ ∧
    cancel.finish? .towardNegative = some ⟨-pz, {}⟩ ∧
    (Plan.join (.block .twoLevel [-pz]) (.block .overlap [])).finish? rn =
      some ⟨-pz, {}⟩ := by decide +kernel

private def exceptional : Plan .binary64 .sum :=
  .join (.block .twoLevel [nan, -inf]) (.block (.chunked 32 66) [inf])

private def invalidProduct : Plan .binary64 .dot :=
  .join (.block .binned [(nan, big)]) (.block .dense [(pz, inf)])

private theorem invalid :
    exceptional.finish? rn = some ⟨nan, { invalidOperation := true }⟩ ∧
    invalidProduct.finish? rn = some ⟨nan, { invalidOperation := true }⟩ := by decide +kernel

-- The guard depends on the count even when the actual sum is zero.
private def narrow : Backend .binary16 .sum := .chunked 41 0
private def z : Binary16 := ⟨0#_⟩

private theorem repartition :
    (Plan.block narrow [z, z]).finish? rn = none ∧
    (Plan.join (.block narrow [z]) (.block narrow [z])).finish? rn = some ⟨z, {}⟩ ∧
    (Plan.join (.block .dense []) (.block narrow [z, z])).run? = none := by decide +kernel

private theorem countGuards :
    Backend.twoLevel.accepts (2 ^ 45) = true ∧ Backend.overlap.accepts (2 ^ 45) = true ∧
    Backend.twoLevel.accepts (2 ^ 45 + 1) = false ∧ Backend.overlap.accepts (2 ^ 45 + 1) = false ∧
    (Backend.chunked 0 66 : Backend .binary64 .sum).accepts 0 = false := by decide +kernel

-- Consumer proof for arbitrary inputs, sizing only the disjoint block.
private theorem mixedDot {F : Std.Interchange} (xs ys : List (Binary F × Binary F))
    (mode : RoundingMode) :
    let n := Chunked.Packed.lowWords F .dot 32 ys.length
    let t : Plan F .dot := .join (.block .binned xs) (.block (.chunked 32 n) ys)
    t.finish? mode = (Plan.block (.dense : Backend F .dot) (ys ++ xs)).finish? mode := by
  apply finish_perm
  · exact List.perm_append_comm
  · simp only [Plan.accepts, chunked_sized (w := 32) (by decide) (le_refl ys.length)]
    rfl

end Silmaril.Numeric.Superaccumulator.Algorithms
