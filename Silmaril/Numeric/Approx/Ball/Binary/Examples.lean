module

import Silmaril.Numeric.Approx.Ball.Binary.Thms

/-! # Directed radius rounding and finite-range guards -/

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

-- Nearest-even rounds 1/10 down in binary16. The certified radius rounds up instead.
example : (0.1 : Binary16).bits = 0x2E66#_ := by decide +kernel
example : ((Ball.mk 0 (1 / 10)).withBinaryRadius? .binary16 (0 : ℚ)).map
    (fun b => b.radius.bits) = some 0x2E67#_ := by decide +kernel

-- Half the least subnormal must round up to the least subnormal.
example : ((Ball.mk 0 (1 / 2 ^ 25)).withBinaryRadius? .binary16 (0 : ℚ)).map
    (fun b => b.radius.bits) = some 1#_ := by decide +kernel

-- Reject a negative radius even if the displacement would make the sum positive.
example : ((Ball.mk 0 (-1)).withBinaryRadius? .binary16 (2 : ℚ)).isNone := by decide +kernel

-- Moving the center of a full-range ball would overflow the binary16 radius.
example : ((Ball.mk 0 65504).withBinaryRadius? .binary16 (1 : ℚ)).isNone := by decide +kernel

-- The two encodings of zero have the same observation. Special values never enter.
example : (Ball.mk (0 : Binary64) (-0 : Binary16)).contains (-0 : Binary32) := by decide +kernel
example : (Ball.mk (0 : ℚ) (0.1 : Binary16)).contains (1 / 10 : ℚ) = false := by decide +kernel
example : Ball.ratRadius? (⟨0x7C00#_⟩ : Binary16) = none := by decide +kernel
example : ((Ball.mk 0 1).withBinaryRadius? .binary32 (⟨0x7E00#_⟩ : Binary16)).isNone :=
  by decide +kernel

-- Exact mixed-format readback, then re-encode the product with a rounded center.
private def square? : Option (Ball Binary16 Binary32) := do
  let a ← (Ball.mk (0.1 : Decimal32) (0.5 : Binary16)).toRat?
  (a.mulRat a).withBinaryRadius? .binary32 (0.01 : Binary16)

example : square?.map (fun b => b.contains (9 / 25 : ℚ)) = some true := by decide +kernel
example : square?.map (fun b => b.contains (37 / 100 : ℚ)) = some false := by decide +kernel

-- The storage guarantee applies even to irrational real members.
example (a : Ball ℚ ℚ) (center : Binary64) (b : Ball Binary64 Binary32) {x : ℝ}
    (h : a.withBinaryRadius? .binary32 center = some b) (hx : Value.finite x ∈ enclose a) :
    Value.finite x ∈ enclose b := Ball.enclose_subset_withBinaryRadius? h hx

-- All real members survive a mixed-precision read, arithmetic and write.
example {a : Ball Binary64 Binary32} {b : Ball Decimal32 Binary16} {p q : Ball ℚ ℚ}
    {c : Binary32} {out : Ball Binary32 Binary64} {x y : ℝ}
    (ha : a.toRat? = some p) (hb : b.toRat? = some q)
    (hout : (p.mulRat q).withBinaryRadius? .binary64 c = some out)
    (hx : Value.finite x ∈ enclose a) (hy : Value.finite y ∈ enclose b) :
    Value.finite (x * y) ∈ enclose out := by
  rw [Ball.enclose_toRat? ha] at hx
  rw [Ball.enclose_toRat? hb] at hy
  exact Ball.enclose_subset_withBinaryRadius? hout (Ball.mulRat_mem hx hy)

-- Radius rounding alone needs no algebraic or metric structure on the center space.
example {X : Type*} (d : X → X → ℝ) (c : X) (r : ℚ) (F : Std.Interchange)
    (hr : 0 ≤ r) (hm : r ≤ F.fmt.maxFinite) :
    ∃ u : ℚ, Ball.ratRadius? (Binary.ofRatWith (F := F) .towardPositive r).value = some u ∧
      (Ball.mk c (r : ℝ)).points d ⊆ (Ball.mk c (u : ℝ)).points d := by
  obtain ⟨u, hu, hru⟩ := Ball.binaryRadius_outward hr hm
  exact ⟨u, (Ball.ratRadius?_eq_some_iff _ _).mpr ⟨hu, hr.trans hru⟩,
    Ball.widen (Rat.cast_le.mpr hru)⟩
