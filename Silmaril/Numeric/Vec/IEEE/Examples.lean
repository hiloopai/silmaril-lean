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

-- Projection preserves the two rounding sites and the flags of each stage.
example {n : Nat} (m₁ m₂ : RoundingMode) (x y z : Vec Binary32 n) (i : Fin n) :
    let p := mul m₁ x y
    let s := add m₂ (values p) z
    let a := Binary.mulWith m₁ (x i) (y i)
    (flags p i, s i) = (a.flags, Binary.addWith m₂ a.value (z i)) := by
  simp only [devectorize]

private def a : Vec Binary32 1 := Vec.broadcast ⟨0x3F800001#_⟩
private def b : Vec Binary32 1 := Vec.broadcast ⟨0x3F7FFFFE#_⟩

-- (1 + 2⁻²³)(1 - 2⁻²³) - 1. The split product rounds to 1.
example : fma .nearestTiesToEven a b (Vec.broadcast (-1)) 0 = ⟨⟨0xA8800000#_⟩, Flags.empty⟩ ∧
    (flags (mul .nearestTiesToEven a b) 0).inexact = true ∧
    (values (sub .nearestTiesToEven (values (mul .nearestTiesToEven a b)) (Vec.broadcast 1)) 0).bits =
      0#_ := by decide +kernel

private def negZero : Vec Binary32 1 := Vec.broadcast ⟨0x80000000#_⟩
private def wide : Vec (Result Binary64) 1 := convert .towardZero negZero

example : sqrt .towardNegative (values wide) 0 = ⟨⟨0x8000000000000000#_⟩, Flags.empty⟩ :=
  by decide +kernel

private def tiny : Vec Binary64 1 := Vec.broadcast ⟨0x3690000000000000#_⟩

example : (convert .towardPositive tiny 0 : Result Binary32) =
    ⟨⟨1#_⟩, { underflow := true, inexact := true }⟩ := by decide +kernel

private def large : Vec (Result Binary32) 1 := ofInt .towardZero (Vec.broadcast 16777217)

example : (flags large 0).inexact = true ∧
    toInt .towardZero .riscvSaturate (.signed 8) true (values large) 0 =
      ⟨127, { invalidOperation := true }⟩ := by decide +kernel
