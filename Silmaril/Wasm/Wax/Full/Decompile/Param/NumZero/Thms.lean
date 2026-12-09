module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Thms
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamNumZero

/-! # Signed zeros read back as their exact bits

For a float type `t` (`f32` or `f64`) and a bit pattern `b` whose exponent and significand fields
are both zero (`+0` and `-0`), the decompiler's spelling
`signedText (floatNeg e m b) (floatMag e m b)` is `0x0p+0`, or `-0x0p+0` exactly when the sign
bit is set. It reads back as exactly `b`:

* `floatLitFast_zero`: the reader `Tools.Wast.floatLitFast?` returns `b`;
* `fn_zero`: so the text relation `Text.FN t` holds, by the reader's soundness
  (`floatLitFast?_sound`);
* `floatBits_zero`: the resolver's `Resolve.floatBits` returns `b.toNat`.

Negative zero is kept: its sign bit is not lost. Other finite patterns are not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm Silmaril.Wasm.Text

/-- **Reader**, signed zeros. -/
theorem floatLitFast_zero (t : FloatType) (b : BitVec t.width)
    (h : b.toNat % 2 ^ (exponBits t + signifBits t) = 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.NumZero.floatLitFast_zero t b h

/-- **Text relation**, signed zeros. -/
theorem fn_zero (t : FloatType) (b : BitVec t.width)
    (h : b.toNat % 2 ^ (exponBits t + signifBits t) = 0) :
    FN t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)).toList b :=
  Tools.Wast.floatLitFast?_sound (floatLitFast_zero t b h)

/-- **Resolver**, signed zeros. -/
theorem floatBits_zero (t : FloatType) (b : BitVec t.width)
    (h : b.toNat % 2 ^ (exponBits t + signifBits t) = 0) :
    Resolve.floatBits t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = .ok b.toNat := by
  simp [Resolve.floatBits, floatLitFast_zero t b h, pure, Except.pure]

end Silmaril.Wasm.Wax.Full.Decompile.Param
