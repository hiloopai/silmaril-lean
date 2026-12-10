module

import Silmaril.Numeric.Superaccumulator.Rounding.Thms

/-! Kernel checks of packed words and complete flags on both sides of rounding thresholds. -/

namespace Silmaril.Numeric.Superaccumulator.Rounding

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def z : Binary16 := ⟨0#_⟩
private def u : Binary16 := ⟨1#_⟩
private def normal : Binary16 := ⟨0x0400#_⟩
private def one : Binary16 := ⟨0x3c00#_⟩
private def half : Binary16 := ⟨0x3800#_⟩
private def quarter : Binary16 := ⟨0x3400#_⟩
private def top : Binary16 := ⟨0x7bff#_⟩
private def inf : Binary16 := ⟨0x7c00#_⟩
private def nan : Binary16 := ⟨0x7e00#_⟩

private def ix : Flags := { inexact := true }
private def uf : Flags := { inexact := true, underflow := true }
private def ov : Flags := { inexact := true, overflow := true }

example : sumWith .towardNegative [] = ⟨z, {}⟩ := by decide +kernel
example : dotWith rn [(-z, one)] = ⟨-z, {}⟩ := by decide +kernel
example : sumWith .towardNegative [one, -one] = ⟨-z, {}⟩ := by decide +kernel
example : sumWith rn [normal, -u] = ⟨⟨0x03ff#_⟩, {}⟩ := by decide +kernel
example : dotWith rn [(-u, half)] = ⟨-z, uf⟩ := by decide +kernel
example : dotWith .nearestTiesToAway [(-u, half)] = ⟨-u, uf⟩ := by decide +kernel

-- Both round to the least normal. Precision-only rounding distinguishes the flags.
private def nearNormal (x : Binary16) := (ofProduct normal one).merge (ofProduct (-u) x)
example : finish (nearNormal half) rn = ⟨normal, uf⟩ ∧
    finish (nearNormal quarter) rn = ⟨normal, ix⟩ := by decide +kernel
example : finish (nearNormal half) rn = (nearNormal half).finish rn ∧
    finish (nearNormal quarter) rn = (nearNormal quarter).finish rn := by decide +kernel

-- Halfway above one (even lower neighbor) and below two (carry to the next binade).
private def halfUlp : Binary16 := ⟨0x1000#_⟩
example : sumWith rn [one, halfUlp] = ⟨one, ix⟩ ∧
    sumWith rn [⟨0x3fff#_⟩, halfUlp] = ⟨⟨0x4000#_⟩, ix⟩ := by decide +kernel

-- At 65520, nearest overflows and truncation does not. At 65536 even truncation overflows.
private def midpoint := (ofScalar top).merge (ofScalar (⟨0x4c00#_⟩ : Binary16))
example : finish midpoint rn = ⟨inf, ov⟩ ∧ finish midpoint .towardZero = ⟨top, ix⟩ := by
  decide +kernel
example : finish midpoint rn = midpoint.finish rn ∧
    finish midpoint .towardZero = midpoint.finish .towardZero := by decide +kernel
example : sumWith rn [top, ⟨0x4c00#_⟩, -u] = ⟨top, ix⟩ := by decide +kernel
example : sumWith .towardZero [top, ⟨0x5000#_⟩] = ⟨top, ov⟩ := by decide +kernel
example : dotWith .towardPositive [(-top, top)] = ⟨-top, ov⟩ ∧
    dotWith .towardNegative [(-top, top)] = ⟨-inf, ov⟩ := by decide +kernel

-- Sticky invalid dominates a quiet NaN even across a merge.
private def bad := (sumState [inf, nan]).merge (sumState [-inf, top])
example : finish bad rn = ⟨nan, { invalidOperation := true }⟩ := by decide +kernel
example : dotWith rn [(inf, z)] = ⟨nan, { invalidOperation := true }⟩ := by decide +kernel
example : sumWith rn [⟨0x7c01#_⟩, nan] = ⟨nan, { invalidOperation := true }⟩ := by
  decide +kernel
example : sumWith rn [⟨0xfe01#_⟩, top] = ⟨nan, {}⟩ ∧
    sumWith rn [-inf, top] = ⟨-inf, {}⟩ := by decide +kernel

private def big : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def residual := (dotState [(big, big), (tiny, tiny)]).merge (ofProduct (-big) big)
example : finish residual .towardPositive = ⟨tiny, uf⟩ ∧
    finish residual .towardPositive = residual.finish .towardPositive := by decide +kernel

private def wide : Binary128 := ⟨0x3fff0000000000000000000000000000#_⟩
example : dotWith rn [(wide, wide)] = ⟨wide, {}⟩ := by decide +kernel

end Silmaril.Numeric.Superaccumulator.Rounding
