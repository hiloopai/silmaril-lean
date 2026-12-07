module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Elab.Literal.Defs
import Mathlib.Tactic.IntervalCases
import all Init.Data.Repr

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param


theorem floatMag_f32_inf (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 = 0) : floatMag 8 23 b.toNat = "inf" := by
  norm_num at he hm
  have hE : b.toNat % 2147483648 / 8388608 % 256 = 255 := by omega
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  norm_num [hE, hm]

theorem floatMag_f32_zero (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 = 0) : floatMag 8 23 b.toNat = "0x0p+0" := by
  norm_num at he hm
  have hE : b.toNat % 2147483648 / 8388608 % 256 = 0 := by omega
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  norm_num [hE, hm]

theorem floatMag_f32_nan (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 ≠ 0) :
    floatMag 8 23 b.toNat = "nan:0x" ++ String.ofList (Nat.toDigits 16 (b.toNat % 2 ^ 23)) := by
  norm_num at he hm
  have hE : b.toNat % 2147483648 / 8388608 % 256 = 255 := by omega
  simp only [floatMag, Decompile.Convert.floatMagnitude]
  norm_num [hE, hm]
  rfl

theorem digitVal_digitChar {d : Nat} (h : d < 16) : Literal.digitVal d.digitChar = some d := by
  interval_cases d <;> rfl

theorem digitChar_ne_underscore {d : Nat} (h : d < 16) : d.digitChar ≠ '_' := by
  interval_cases d <;> decide

/-- The hexadecimal step of `Literal.digits 16`. -/
def hexStep (acc : Nat) (c : Char) : Option Nat :=
  (Literal.digitVal c).bind fun d => if d < 16 then some (acc * 16 + d) else none

theorem filter_toDigits16 (n : Nat) :
    (Nat.toDigits 16 n).filter (· != '_') = Nat.toDigits 16 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h : n < 16
    · simp [h, digitChar_ne_underscore h]
    · have h16 : n % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [h, ↓reduceIte, List.filter_append, ih (n / 16) (by omega)]
      simp [digitChar_ne_underscore h16]

theorem foldlM_toDigits16 (n : Nat) : ∀ a,
    (Nat.toDigits 16 n).foldlM hexStep a = some (a * 16 ^ (Nat.toDigits 16 n).length + n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h : n < 16
    · simp [h, hexStep, digitVal_digitChar h]
    · have h16 : n % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [h, ↓reduceIte, List.foldlM_append, ih (n / 16) (by omega), List.length_append]
      simp [hexStep, digitVal_digitChar h16, h16, Option.bind, pow_succ]
      have := Nat.div_add_mod n 16
      ring_nf; omega

theorem digits_toDigits16 (n : Nat) : Literal.digits 16 (Nat.toDigits 16 n) = some n := by
  have hne : Nat.toDigits 16 n ≠ [] := Nat.toDigits_ne_nil
  have hf := foldlM_toDigits16 n 0
  simp only [Literal.digits, filter_toDigits16, List.isEmpty_iff, hne, ↓reduceIte]
  unfold hexStep at hf
  simpa using hf

theorem floatType_nan_payload (p : Nat) (hp0 : p ≠ 0) (hp : p < 2 ^ 23) :
    Literal.floatType ("nan:0x" ++ String.ofList (Nat.toDigits 16 p)) = .float := by
  have hd := digits_toDigits16 p
  have hne : Nat.toDigits 16 p ≠ [] := Nat.toDigits_ne_nil
  simp [Literal.floatType, Literal.isFloat32, hd, hp0]
  intro _ _
  norm_num at hp
  exact hp

theorem floatType_zero : Literal.floatType "0x0p+0" = .float := by
  simp [Literal.floatType, Literal.isFloat32, Literal.finiteParts, Literal.splitAt, Literal.digits,
    Literal.digitVal, Literal.expo]

theorem floatType_inf : Literal.floatType "inf" = .float := by
  simp [Literal.floatType, Literal.isFloat32]

theorem floatType_f32_inf (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 = 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  rw [floatMag_f32_inf b he hm]; exact floatType_inf

theorem floatType_f32_zero (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 0)
    (hm : b.toNat % 2 ^ 23 = 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  rw [floatMag_f32_zero b he hm]; exact floatType_zero

theorem floatType_f32_nan (b : BitVec 32) (he : b.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (hm : b.toNat % 2 ^ 23 ≠ 0) : Literal.floatType (floatMag 8 23 b.toNat) = .float := by
  rw [floatMag_f32_nan b he hm]
  exact floatType_nan_payload _ hm (Nat.mod_lt _ (by decide))

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Classifier
