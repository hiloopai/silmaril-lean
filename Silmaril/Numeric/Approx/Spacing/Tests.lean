module

import Silmaril.Numeric.Approx.Spacing.Thms

/-! Boundary checks on actual encodings, with exact rational gaps. -/

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Spacing
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Unum.TypeIII

example : True := by
  fail_if_success have : FiniteGrid ℚ := inferInstance
  fail_if_success have : FiniteGrid ℝ := inferInstance
  fail_if_success have : FiniteGrid Dyadic := inferInstance
  fail_if_success have : FiniteGrid Silmaril.Numeric.Exact.Decimal := inferInstance
  fail_if_success have : FiniteGrid X87Extended80 := inferInstance
  fail_if_success have : Formats.HasFormat (Posit 8) := inferInstance
  trivial

private def half := Radix.binary .binary16
private def one : Binary16 := ⟨0x3c00⟩
private def minusOne : Binary16 := ⟨0xbc00⟩

example : ulpAt one = some (1 / 1024) ∧ gapUp one = epsilon? one ∧
    gapDown one = some (1 / 2048) ∧ half.unitRoundoff = 1 / 2048 := by decide +kernel
example : ulpAt minusOne = ulpAt one ∧ gapUp minusOne = gapDown one ∧
    gapDown minusOne = gapUp one ∧ epsilon? minusOne = none := by decide +kernel
example : sample? (⟨0x8000⟩ : Binary16) = sample? (⟨0⟩ : Binary16) ∧
    gapDown (⟨0⟩ : Binary16) = some half.minSubnormal ∧
    gapUp (⟨0⟩ : Binary16) = some half.minSubnormal := by decide +kernel
example : isSubnormal? (⟨0⟩ : Binary16) = some false ∧
    isSubnormal? (⟨0x83ff⟩ : Binary16) = some true ∧
    isSubnormal? (⟨0x400⟩ : Binary16) = some false ∧
    gapUp (⟨0x3ff⟩ : Binary16) = some half.minSubnormal ∧
    gapDown (⟨0x400⟩ : Binary16) = some half.minSubnormal := by decide +kernel

private def largest : Binary16 := ⟨0x7bff⟩
example : ulpAt largest = some 32 ∧ gapDown largest = some 32 ∧ gapUp largest = none ∧
    gapDown (⟨0xfbff⟩ : Binary16) = none := by decide +kernel
example : half.nextUp? (toGeneralExact largest) = some ⊤ ∧
    half.nextUp? ⊥ = some (Extended.finite (-65504)) ∧
    half.nextDown? ⊤ = some (Extended.finite 65504) ∧ half.nextUp? ⊤ = none ∧
    half.nextDown? .nan = none := by decide +kernel
example : ulpAt (⟨0xfc00⟩ : Binary16) = none ∧ gapDown (⟨0x7c00⟩ : Binary16) = none ∧
    sample? (⟨0x7c01⟩ : Binary16) = none := by decide +kernel

-- Both inputs deliver the least normal. The unbounded-exponent result differs.
private def deliver (t : TininessDetection) (k : ℚ) :=
  Std.roundQ .binary16 t .nearestTiesToEven false (half.minNormal - half.minSubnormal / k)

example : (deliver .beforeRounding 4).2.underflow = true ∧
    (deliver .afterRounding 4).2.underflow = false ∧
    (deliver .afterRounding 4).1 = .fin false half.minNormal := by decide +kernel
example : (deliver .afterRounding 2).2.underflow = true ∧
    (deliver .afterRounding 2).1 = .fin false half.minNormal := by decide +kernel

private def dec := Radix.decimal .decimal32
example : sample? (1.00 : Decimal32) = sample? (1 : Decimal32) ∧
    gapDown (1 : Decimal32) = some (1 / 10000000) ∧
    epsilon? (1 : Decimal32) = some (1 / 1000000) ∧
    dec.unitRoundoff = 1 / 2000000 := by decide +kernel
example : isSubnormal? (-1e-101 : Decimal32) = some true ∧
    gapDown (1e-95 : Decimal32) = some dec.minSubnormal ∧
    gapUp (9.999999e96 : Decimal32) = none ∧
    isSubnormal? (.inf true : Decimal32) = none := by decide +kernel

private def rounded := Decimal.ofRatWith (F := .decimal32) .nearestTiesToEven
  (dec.minNormal - dec.minSubnormal / 2)
example : rounded.flags.underflow = true ∧ isSubnormal? rounded.value = some false ∧
    read? rounded.value = some dec.minNormal := by decide +kernel

private def fixed := FixedPoint.Number.ofRawWrapping .q1_15
example : gapDown (fixed (-32768)) = none ∧ gapUp (fixed 32767) = none ∧
    ulpAt (fixed 32767) = some (1 / 32768) ∧ gapUp (fixed (-1)) = some (1 / 32768) ∧
    epsilon? (fixed 32767) = none ∧ isSubnormal? (fixed 1) = none := by decide +kernel

private def p (u : BitVec 8) : Posit 8 := ⟨u, by decide⟩

-- At the regime transition to 16 the outward spacing grows by a factor of four.
example : epsilon? (p 0x40) = some (1 / 8) ∧ gapDown (p 0x60) = some 1 ∧
    ulpAt (p 0x60) = some 4 ∧ gapUp (p 0xa0) = some 1 ∧
    ulpAt (p 0xa0) = some 4 := by decide +kernel
example : gapUp (p 0) = some (2 ^ (-24 : ℤ)) ∧ gapUp (p 0x7f) = none ∧
    ulpAt (p 0x7f) = gapDown (p 0x7f) ∧ gapDown (p 0x81) = none ∧
    sample? (p 0x80) = none := by decide +kernel

example (x : Formats.Supported80) {d : ℚ} (h : gapUp x = some d) :
    ∃ q, read? x = some q ∧ Adjacent (Image (read? (α := Formats.Supported80))) q (q + d) :=
  gapUp_spec h

-- Two-bit posits represent one exactly but have no finite successor there.
private def last2 : Posit 2 := ⟨1, by decide⟩
example : read? last2 = some 1 ∧ epsilon? last2 = none ∧ ulpAt last2 = some 1 :=
  by decide +kernel

-- Apply the general law without reducing the maximum finite magnitude.
example (x : Binary128) (hx : read? x = some 1) :
    epsilon? x = some (2 ^ (-112 : ℤ)) := floating_epsilon (.binary .binary128) x hx
example (x : Decimal128) (hx : read? x = some 1) :
    epsilon? x = some (10 ^ (-33 : ℤ)) := floating_epsilon (.decimal .decimal128) x hx
