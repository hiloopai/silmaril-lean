module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Defs
public import Silmaril.Wasm.Text.Values

@[expose] public section

/-! # Proofs: signed zeros read back as their exact bits

For an `f32` or `f64` pattern whose exponent and significand fields are zero (`+0` and `-0`),
the decompiler's spelling is `0x0p+0`, under `-` exactly when the sign bit is set, and
`Tools.Wast.floatLitFast?` reads it back as exactly the bits. The two readings of the concrete
spellings are evaluated by `decide`, by kernel reduction.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumZero

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm Silmaril.Wasm.Text

theorem mag_zero (e m x : Nat) (he : 1 ≤ e) (h : x % 2 ^ (e + m) = 0) :
    floatMag e m x = "0x0p+0" := by
  have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
  unfold floatMag Decompile.Convert.floatMagnitude
  rw [h]
  have hz : (0 : Nat) ≠ 2 ^ e - 1 := by omega
  simp [hz]

theorem f32_pos : Tools.Wast.floatLitFast? .f32 "0x0p+0" = some 0 := by decide
theorem f32_neg : Tools.Wast.floatLitFast? .f32 ("-" ++ "0x0p+0") = some 0x80000000 := by decide
theorem f64_pos : Tools.Wast.floatLitFast? .f64 "0x0p+0" = some 0 := by decide
theorem f64_neg :
    Tools.Wast.floatLitFast? .f64 ("-" ++ "0x0p+0") = some 0x8000000000000000 := by decide

/-- **Signed zeros**: the reader returns exactly the bits. -/
theorem floatLitFast_zero (t : FloatType) (b : BitVec t.width)
    (h : b.toNat % 2 ^ (exponBits t + signifBits t) = 0) :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b := by
  rw [mag_zero _ _ _ (by cases t <;> decide) h]
  have hlt := b.isLt
  generalize hn : floatNeg (exponBits t) (signifBits t) b.toNat = neg
  unfold floatNeg at hn
  cases t <;> cases neg <;> simp only [exponBits, signifBits, FloatType.width, signedText,
    Bool.false_eq_true, ↓reduceIte] at h hlt hn ⊢
  · rw [f32_pos]; congr 1; apply BitVec.eq_of_toNat_eq; simp [FloatType.width] at h hlt hn ⊢; omega
  · rw [f32_neg]; congr 1; apply BitVec.eq_of_toNat_eq; simp [FloatType.width] at h hlt hn ⊢; omega
  · rw [f64_pos]; congr 1; apply BitVec.eq_of_toNat_eq; simp [FloatType.width] at h hlt hn ⊢; omega
  · rw [f64_neg]; congr 1; apply BitVec.eq_of_toNat_eq; simp [FloatType.width] at h hlt hn ⊢; omega

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumZero
