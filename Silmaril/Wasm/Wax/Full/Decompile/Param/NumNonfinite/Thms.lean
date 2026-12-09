module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumNonfinite

/-! # Non-finite decompiled float literals read back as their exact bits

For a float type `t` (`f32` or `f64`) and a bit pattern `b` whose exponent field is all ones
(`+inf`, `-inf` and every NaN payload of either sign), the decompiler's literal spelling
`signedText (floatNeg e m b) (floatMag e m b)` reads back as exactly `b`. That spelling is
`inf`, or `nan:0x` and the payload, under `-` exactly when the sign bit is set. The theorems
state this at three levels:

* `fn_nonfinite`: the WebAssembly text relation `Text.FN t` holds between spelling and bits;
* `floatLitFast_nonfinite`: the reader `Tools.Wast.floatLitFast?` returns `b`;
* `floatBits_nonfinite`: the resolver's `Resolve.floatBits` returns `b.toNat`. This is the path
  lowering takes: `-lit` is folded into a `const` with text `"-" ++ lit`.

The finite patterns (`0x0p+0`, subnormal and normal hexadecimal floats) are not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text

/-- **Text relation**, non-finite patterns. -/
theorem fn_nonfinite (t : FloatType) (b : BitVec t.width)
    (hexp : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 2 ^ exponBits t - 1) :
    FN t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)).toList b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumNonfinite.fn_nonfinite t b hexp

/-- **Reader**, non-finite patterns. -/
theorem floatLitFast_nonfinite (t : FloatType) (b : BitVec t.width)
    (hexp : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 2 ^ exponBits t - 1) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumNonfinite.floatLitFast_nonfinite t b hexp

/-- **Resolver**, non-finite patterns. -/
theorem floatBits_nonfinite (t : FloatType) (b : BitVec t.width)
    (hexp : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 2 ^ exponBits t - 1) :
    Resolve.floatBits t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = .ok b.toNat := by
  simp [Resolve.floatBits, floatLitFast_nonfinite t b hexp, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Decompile.Param
