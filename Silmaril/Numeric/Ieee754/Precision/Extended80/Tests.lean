module

import Silmaril.Numeric.Ieee754.Precision.Extended80.Thms

/-! # Kernel checks of the two words and IEEE flags at full x87 precision -/

namespace Silmaril.Numeric.Ieee754.Precision.Extended80

open Silmaril.Numeric.Ieee754.Std

private def rounded (s : Bool) (m e : ℤ) (mode := RoundingMode.nearestTiesToEven) :
    X87Extended80 × Flags :=
  let x := (Silmaril.Numeric.Exact.Dyadic.ofScaled m e).toRat
  let p := roundQ .x87Extended .afterRounding mode s x
  (X87Extended80.ofFields (X87.encode p.1), p.2)

private theorem leastSubnormal : rounded false 1 (-16445) =
    (⟨0, 1⟩, {}) := by decide +kernel

private theorem negativeTieToZero : rounded true 1 (-16446) =
    (⟨0x8000, 0⟩, { underflow := true, inexact := true }) := by decide +kernel

private theorem tieToNormal : rounded false (2 ^ 64 - 1) (-16446) =
    (⟨1, 0x8000000000000000⟩, { underflow := true, inexact := true }) := by decide +kernel

private theorem evenDown : rounded false (2 ^ 64 + 1) (-64) =
    (⟨0x3FFF, 0x8000000000000000⟩, { inexact := true }) := by decide +kernel

private theorem evenUp : rounded false (2 ^ 64 + 3) (-64) =
    (⟨0x3FFF, 0x8000000000000002⟩, { inexact := true }) := by decide +kernel

private theorem largestFinite : rounded false (2 ^ 64 - 1) 16320 =
    (⟨0x7FFE, 0xFFFFFFFFFFFFFFFF⟩, {}) := by decide +kernel

private theorem tieToInfinity : rounded true (2 ^ 65 - 1) 16319 =
    (⟨0xFFFF, 0x8000000000000000⟩, { overflow := true, inexact := true }) := by decide +kernel

private theorem directedOverflow : rounded false 1 16384 .towardZero =
    (⟨0x7FFE, 0xFFFFFFFFFFFFFFFF⟩, { overflow := true, inexact := true }) := by decide +kernel

end Silmaril.Numeric.Ieee754.Precision.Extended80
