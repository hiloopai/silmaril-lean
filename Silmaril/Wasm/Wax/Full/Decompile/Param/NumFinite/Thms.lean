module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumFinite

/-! # Finite nonzero decompiled float literals read back as their exact bits

Fix a float type `t` (`f32` or `f64`) and a bit pattern `b : BitVec t.width`. Write
`X = b / 2^m % 2^e` for its exponent field and `M = b % 2^m` for its fraction field, with
`e = exponBits t` and `m = signifBits t`. The decompiler's spelling is
`signedText (floatNeg e m b) (floatMag e m b)`, the production sign and magnitude.

The two finite nonzero cases are stated separately:

* **normal** (`1 ≤ X`, `X ≠ 2^e - 1`): the spelling is `±0x1.<frac>p±k`;
* **subnormal** (`X = 0`, `M ≠ 0`): the spelling is `±0x0.<frac>p-k`.

In each case the spelling reads back as exactly `b`:

* `floatLitFast_normal`, `floatLitFast_subnormal`: the reader `Tools.Wast.floatLitFast?` returns
  `b`;
* `fn_finite`: so the text relation `Text.FN t` holds, by the reader's soundness;
* `floatBits_normal`, `floatBits_subnormal`: the resolver's `Resolve.floatBits` returns
  `b.toNat`.

Coverage: every statement is for both widths (any `t`) and both signs (any sign bit of `b`).
There are no other assumptions on `b`. With the signed-zero (`NumZero`) and non-finite
(`NumNonfinite`) headers, every pattern is covered: `floatBits_decompiled` has no hypotheses.

The boundary examples at the end are instances of these theorems, checked by the kernel: the
smallest and largest subnormal, the smallest and largest normal, and `1`, of both signs, at both
widths. They are not executable guards.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text

/-- **Reader**, finite nonzero patterns (normal or subnormal). -/
theorem floatLitFast_finite (t : FloatType) (b : BitVec t.width)
    (hX : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1)
    (hnz : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 0 ∨ b.toNat % 2 ^ signifBits t ≠ 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumFinite.floatLitFast_finite t b hX hnz

/-- **Reader**, normal patterns. -/
theorem floatLitFast_normal (t : FloatType) (b : BitVec t.width)
    (h1 : 1 ≤ b.toNat / 2 ^ signifBits t % 2 ^ exponBits t)
    (h2 : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b :=
  floatLitFast_finite t b h2 (.inl (by omega))

/-- **Reader**, subnormal patterns. -/
theorem floatLitFast_subnormal (t : FloatType) (b : BitVec t.width)
    (h0 : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 0)
    (hM : b.toNat % 2 ^ signifBits t ≠ 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b :=
  floatLitFast_finite t b (by rw [h0]; cases t <;> decide) (.inr hM)

/-- **Text relation**, finite nonzero patterns. -/
theorem fn_finite (t : FloatType) (b : BitVec t.width)
    (hX : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1)
    (hnz : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 0 ∨ b.toNat % 2 ^ signifBits t ≠ 0) :
    FN t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)).toList b :=
  Tools.Wast.floatLitFast?_sound (floatLitFast_finite t b hX hnz)

/-- **Resolver**, normal patterns. -/
theorem floatBits_normal (t : FloatType) (b : BitVec t.width)
    (h1 : 1 ≤ b.toNat / 2 ^ signifBits t % 2 ^ exponBits t)
    (h2 : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t ≠ 2 ^ exponBits t - 1) :
    Resolve.floatBits t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = .ok b.toNat := by
  simp [Resolve.floatBits, floatLitFast_normal t b h1 h2, pure, Except.pure]

/-- **Resolver**, subnormal patterns. -/
theorem floatBits_subnormal (t : FloatType) (b : BitVec t.width)
    (h0 : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 0)
    (hM : b.toNat % 2 ^ signifBits t ≠ 0) :
    Resolve.floatBits t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = .ok b.toNat := by
  simp [Resolve.floatBits, floatLitFast_subnormal t b h0 hM, pure, Except.pure]

/-- **Resolver, every pattern**: zero, subnormal, normal, infinite and NaN. -/
theorem floatBits_decompiled (t : FloatType) (b : BitVec t.width) :
    Resolve.floatBits t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = .ok b.toNat := by
  simp [Resolve.floatBits, Proofs.Wasm.Wax.Full.Decompile.Param.NumFinite.floatLitFast_all t b,
    pure, Except.pure]

/-! ## Boundary examples

Kernel-checked instances of the theorems above, at both widths and both signs. Their field
conditions are closed by `decide` on natural numbers. -/

section Examples

/-- `f32` smallest subnormal, positive and negative. -/
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x00000001) (floatMag 8 23 0x00000001)) = .ok 0x00000001 :=
  floatBits_subnormal .f32 0x00000001#32 (by decide) (by decide)
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x80000001) (floatMag 8 23 0x80000001)) = .ok 0x80000001 :=
  floatBits_subnormal .f32 0x80000001#32 (by decide) (by decide)

/-- `f32` largest subnormal, positive and negative. -/
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x007fffff) (floatMag 8 23 0x007fffff)) = .ok 0x007fffff :=
  floatBits_subnormal .f32 0x007fffff#32 (by decide) (by decide)
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x807fffff) (floatMag 8 23 0x807fffff)) = .ok 0x807fffff :=
  floatBits_subnormal .f32 0x807fffff#32 (by decide) (by decide)

/-- `f32` smallest normal, positive and negative. -/
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x00800000) (floatMag 8 23 0x00800000)) = .ok 0x00800000 :=
  floatBits_normal .f32 0x00800000#32 (by decide) (by decide)
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x80800000) (floatMag 8 23 0x80800000)) = .ok 0x80800000 :=
  floatBits_normal .f32 0x80800000#32 (by decide) (by decide)

/-- `f32` one, positive and negative. -/
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x3f800000) (floatMag 8 23 0x3f800000)) = .ok 0x3f800000 :=
  floatBits_normal .f32 0x3f800000#32 (by decide) (by decide)
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0xbf800000) (floatMag 8 23 0xbf800000)) = .ok 0xbf800000 :=
  floatBits_normal .f32 0xbf800000#32 (by decide) (by decide)

/-- `f32` largest normal, positive and negative. -/
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0x7f7fffff) (floatMag 8 23 0x7f7fffff)) = .ok 0x7f7fffff :=
  floatBits_normal .f32 0x7f7fffff#32 (by decide) (by decide)
example : Resolve.floatBits .f32
    (signedText (floatNeg 8 23 0xff7fffff) (floatMag 8 23 0xff7fffff)) = .ok 0xff7fffff :=
  floatBits_normal .f32 0xff7fffff#32 (by decide) (by decide)

/-- `f64` smallest subnormal, positive and negative. -/
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x0000000000000001) (floatMag 11 52 0x0000000000000001)) = .ok 0x0000000000000001 :=
  floatBits_subnormal .f64 0x0000000000000001#64 (by decide) (by decide)
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x8000000000000001) (floatMag 11 52 0x8000000000000001)) = .ok 0x8000000000000001 :=
  floatBits_subnormal .f64 0x8000000000000001#64 (by decide) (by decide)

/-- `f64` largest subnormal, positive and negative. -/
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x000fffffffffffff) (floatMag 11 52 0x000fffffffffffff)) = .ok 0x000fffffffffffff :=
  floatBits_subnormal .f64 0x000fffffffffffff#64 (by decide) (by decide)
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x800fffffffffffff) (floatMag 11 52 0x800fffffffffffff)) = .ok 0x800fffffffffffff :=
  floatBits_subnormal .f64 0x800fffffffffffff#64 (by decide) (by decide)

/-- `f64` smallest normal, positive and negative. -/
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x0010000000000000) (floatMag 11 52 0x0010000000000000)) = .ok 0x0010000000000000 :=
  floatBits_normal .f64 0x0010000000000000#64 (by decide) (by decide)
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x8010000000000000) (floatMag 11 52 0x8010000000000000)) = .ok 0x8010000000000000 :=
  floatBits_normal .f64 0x8010000000000000#64 (by decide) (by decide)

/-- `f64` one, positive and negative. -/
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x3ff0000000000000) (floatMag 11 52 0x3ff0000000000000)) = .ok 0x3ff0000000000000 :=
  floatBits_normal .f64 0x3ff0000000000000#64 (by decide) (by decide)
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0xbff0000000000000) (floatMag 11 52 0xbff0000000000000)) = .ok 0xbff0000000000000 :=
  floatBits_normal .f64 0xbff0000000000000#64 (by decide) (by decide)

/-- `f64` largest normal, positive and negative. -/
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0x7fefffffffffffff) (floatMag 11 52 0x7fefffffffffffff)) = .ok 0x7fefffffffffffff :=
  floatBits_normal .f64 0x7fefffffffffffff#64 (by decide) (by decide)
example : Resolve.floatBits .f64
    (signedText (floatNeg 11 52 0xffefffffffffffff) (floatMag 11 52 0xffefffffffffffff)) = .ok 0xffefffffffffffff :=
  floatBits_normal .f64 0xffefffffffffffff#64 (by decide) (by decide)

end Examples

end Silmaril.Wasm.Wax.Full.Decompile.Param
