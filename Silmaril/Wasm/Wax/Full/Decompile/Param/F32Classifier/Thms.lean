module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Classifier

/-! # The f32 literal classifier on the decompiler's own magnitudes, by bit class

For `b : BitVec 32`, write `E = b.toNat / 2^23 % 2^8` for the exponent field and
`M = b.toNat % 2^23` for the mantissa. The decompiler spells the unsigned magnitude as
`floatMag 8 23 b.toNat`. The sign bit is not part of it.

* `floatMag_f32_inf`: if `E = 255` and `M = 0`, the magnitude is `"inf"`.
* `floatMag_f32_nan`: if `E = 255` and `M ≠ 0`, it is `"nan:0x"` followed by `M` in lowercase hex.
* `floatMag_f32_zero`: if `E = 0` and `M = 0`, it is `"0x0p+0"`.
* `floatType_f32_inf`, `floatType_f32_nan`, `floatType_f32_zero`: in each of these three classes,
  production `Literal.floatType` classifies the magnitude as `.float`. That is the classifier
  premise of the f32 literal and cast elaboration steps.
* `digits_toDigits16`, `floatType_nan_payload`: the reusable pieces. `Literal.digits 16` reads
  back `Nat.toDigits 16 n` as `n`, and every payload `0 < p < 2^23` spelled `nan:0x<hex p>`
  is an `f32` literal.

**Not covered:** finite nonzero magnitudes (normal, `0x1.…`, and subnormal, `0x0.…`). For those
the classifier premise stays open.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.F32Classifier

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem floatMag_f32_inf (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 = 0) : floatMag 8 23 b.toNat = "inf" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatMag_f32_inf b he hm

theorem floatMag_f32_zero (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 = 0) : floatMag 8 23 b.toNat = "0x0p+0" :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatMag_f32_zero b he hm

theorem floatMag_f32_nan (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    floatMag 8 23 b.toNat = "nan:0x" ++ String.ofList (Nat.toDigits 16 (b.toNat % 2 ^ 23)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatMag_f32_nan b he hm

theorem digits_toDigits16 (n : Nat) : Literal.digits 16 (Nat.toDigits 16 n) = some n :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.digits_toDigits16 n

theorem floatType_nan_payload (p : Nat) (hp0 : p ≠ 0) (hp : p < 2 ^ 23) :
    Literal.floatType ("nan:0x" ++ String.ofList (Nat.toDigits 16 p)) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatType_nan_payload p hp0 hp

theorem floatType_f32_inf (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 = 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatType_f32_inf b he hm

theorem floatType_f32_zero (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 = 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatType_f32_zero b he hm

theorem floatType_f32_nan (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 ≠ 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float :=
  Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier.floatType_f32_nan b he hm

end Silmaril.Wasm.Wax.Full.Decompile.Param.F32Classifier
