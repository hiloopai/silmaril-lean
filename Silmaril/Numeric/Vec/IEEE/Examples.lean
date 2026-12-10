module

import Silmaril.Numeric.Vec.IEEE.Thms

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Vec.IEEE

-- Gather both the rounded value and its exceptions from the same source lane.
example {n m : Nat} (mode : RoundingMode) (p : Fin m → Fin n) (keep : Vec.Mask n)
    (x y old : Vec Binary64 n) (i : Fin m) :
    let r := masked keep (div mode x y) old
    let j := p i
    (Vec.gather p (values r) i, Vec.gather p (flags r) i) =
      (if keep j then (Binary.divWith mode (x j) (y j)).value else old j,
       if keep j then (Binary.divWith mode (x j) (y j)).flags else Flags.empty) := by
  simp only [devectorize]

private def halfUlp : Vec Binary32 1 := Vec.broadcast ⟨0x33800000#_⟩

example : add .towardPositive (Vec.broadcast 1) halfUlp 0 =
    ⟨⟨0x3F800001#_⟩, { inexact := true }⟩ := by decide +kernel

example : add .towardNegative (Vec.broadcast 1) halfUlp 0 =
    ⟨⟨0x3F800000#_⟩, { inexact := true }⟩ := by decide +kernel

-- The inactive lane retains a signaling NaN payload without inheriting division by zero.
private def quotient : Vec (Result Binary64) 2 :=
  masked (fun i => i.val == 0) (div .nearestTiesToEven (Vec.broadcast 1) (Vec.broadcast 0))
    (Vec.broadcast ⟨0x7FF0000000000042#_⟩)

example : quotient 0 = ⟨⟨0x7FF0000000000000#_⟩, { divisionByZero := true }⟩ ∧
    quotient 1 = ⟨⟨0x7FF0000000000042#_⟩, Flags.empty⟩ := by decide +kernel
