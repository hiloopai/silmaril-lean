module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Defs
public import Silmaril.Wasm.Text.ValuesExamplesLemmas

@[expose] public section

/-! # Proofs: non-finite decompiled float literals read back as their bits

For an `f32` or `f64` bit pattern whose exponent field is all ones (±inf and every NaN, of either
sign), the decompiler's spelling `signedText (floatNeg e m b) (floatMag e m b)` is `inf`, or
`nan:0x` and the hexadecimal payload, under a `-` exactly when the sign bit is set. This file
proves:

* `fn_nonfinite`: the text relation `Text.FN t` holds between the spelling and the bits;
* `floatLitFast_nonfinite`: the reader `Tools.Wast.floatLitFast?` (used by `Resolve.floatBits`)
  returns exactly the bits.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumNonfinite

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm Silmaril.Wasm.Text Silmaril.Formats.SExpEncoding
open Silmaril.Formats.SExpEncoding.Wat

/-! ## Hexadecimal digits -/

theorem hexDigit_facts :
    ∀ k, k < 16 → IsHexDigit (Nat.digitChar k) ∧ hexVal (Nat.digitChar k) = k := by
  intro k hk
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _
  | 12, _ | 13, _ | 14, _ | 15, _ =>
    first
    | rw [Nat.digitChar_eq_zero.2 rfl] | rw [Nat.digitChar_eq_one.2 rfl]
    | rw [Nat.digitChar_eq_two.2 rfl] | rw [Nat.digitChar_eq_three.2 rfl]
    | rw [Nat.digitChar_eq_four.2 rfl] | rw [Nat.digitChar_eq_five.2 rfl]
    | rw [Nat.digitChar_eq_six.2 rfl] | rw [Nat.digitChar_eq_seven.2 rfl]
    | rw [Nat.digitChar_eq_eight.2 rfl] | rw [Nat.digitChar_eq_nine.2 rfl]
    | rw [Nat.digitChar_eq_a.2 rfl] | rw [Nat.digitChar_eq_b.2 rfl]
    | rw [Nat.digitChar_eq_c.2 rfl] | rw [Nat.digitChar_eq_d.2 rfl]
    | rw [Nat.digitChar_eq_e.2 rfl] | rw [Nat.digitChar_eq_f.2 rfl]
    decide
  | _ + 16, hk => omega

theorem hexNum_toDigits : ∀ n : Nat, HexNum (Nat.toDigits 16 n) n
  | n => by
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      have := HexNum.one (hexDigit_facts n h).1
      rwa [(hexDigit_facts n h).2] at this
    · rename_i h
      have ih := hexNum_toDigits (n / 16)
      have hd := hexDigit_facts (n % 16) (Nat.mod_lt n (by decide))
      have := HexNum.snoc ih hd.1
      rwa [hd.2, Nat.div_add_mod] at this
  termination_by n => n
  decreasing_by omega

/-! ## The emitted spelling -/

theorem mag_nonfinite (e m x : Nat) (hexp : x / 2 ^ m % 2 ^ e = 2 ^ e - 1) :
    floatMag e m x = if x % 2 ^ m = 0 then "inf"
      else "nan:0x" ++ String.ofList (Nat.toDigits 16 (x % 2 ^ m)) := by
  have h1 : x % 2 ^ (e + m) / 2 ^ m % 2 ^ e = 2 ^ e - 1 := by
    rw [show 2 ^ (e + m) = 2 ^ m * 2 ^ e by rw [Nat.pow_add, Nat.mul_comm],
      Nat.mod_mul_right_div_self, Nat.mod_mod, hexp]
  have h2 : x % 2 ^ (e + m) % 2 ^ m = x % 2 ^ m :=
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
  unfold floatMag Decompile.Convert.floatMagnitude
  simp only [h1, h2, beq_self_eq_true, ↓reduceIte]
  by_cases hm : x % 2 ^ m = 0
  · simp [hm]
  · simp [hm, toString]

/-- The bit layout: sign, exponent and significand fields. -/
theorem bits_decomp (t : FloatType) (x : Nat) (hx : x < 2 ^ t.width) :
    x = x / 2 ^ (exponBits t + signifBits t) % 2 * 2 ^ (t.width - 1) +
      (x / 2 ^ signifBits t % 2 ^ exponBits t) * 2 ^ signifBits t + x % 2 ^ signifBits t := by
  cases t <;> simp [exponBits, signifBits, FloatType.width] at hx ⊢ <;> omega

/-! ## The text relation and the reader -/

section Nonfinite

variable (t : FloatType) (b : BitVec t.width)
  (hexp : b.toNat / 2 ^ signifBits t % 2 ^ exponBits t = 2 ^ exponBits t - 1)
include hexp

theorem bits_eq :
    b = BitVec.ofNat t.width
      (if floatNeg (exponBits t) (signifBits t) b.toNat then
        infBits t + b.toNat % 2 ^ signifBits t + 2 ^ (t.width - 1)
      else infBits t + b.toNat % 2 ^ signifBits t) := by
  have hd := bits_decomp t b.toNat b.isLt
  rw [hexp] at hd
  apply BitVec.eq_of_toNat_eq
  have hlt := b.isLt
  unfold floatNeg infBits
  rw [BitVec.toNat_ofNat]
  by_cases hs : (b.toNat / 2 ^ (exponBits t + signifBits t) % 2 == 1) = true
  · simp only [hs, ↓reduceIte]
    simp only [beq_iff_eq] at hs
    cases t <;> simp only [exponBits, signifBits, FloatType.width] at hd hlt hs ⊢ <;> omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    simp only [beq_iff_eq] at hs
    cases t <;> simp only [exponBits, signifBits, FloatType.width] at hd hlt hs ⊢ <;> omega

/-- **The text relation**: the spelling of a non-finite pattern denotes it. -/
theorem fn_nonfinite :
    FN t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)).toList b := by
  rw [mag_nonfinite _ _ _ hexp]
  have hb := bits_eq t b hexp
  have hman : b.toNat % 2 ^ signifBits t < 2 ^ signifBits t := Nat.mod_lt _ (by positivity)
  refine ⟨if floatNeg (exponBits t) (signifBits t) b.toNat then ['-'] else [],
    (if b.toNat % 2 ^ signifBits t = 0 then "inf"
      else "nan:0x" ++ String.ofList (Nat.toDigits 16 (b.toNat % 2 ^ signifBits t))).toList,
    if floatNeg (exponBits t) (signifBits t) b.toNat then -1 else 1,
    if b.toNat % 2 ^ signifBits t = 0 then .inf else .nanPayload (b.toNat % 2 ^ signifBits t),
    infBits t + b.toNat % 2 ^ signifBits t, ?_, ?_, ?_, ?_, ?_⟩
  · cases floatNeg (exponBits t) (signifBits t) b.toNat <;> simp [signedText, String.toList_append]
  · rw [ValuesExamples.signChars_iff]
    cases floatNeg (exponBits t) (signifBits t) b.toNat <;> simp [ValuesExamples.signCands]
  · by_cases hm : b.toNat % 2 ^ signifBits t = 0
    · simp only [hm, ↓reduceIte]
      exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    · simp only [hm, ↓reduceIte, String.toList_append, String.toList_ofList]
      exact .inr (.inr (.inr (.inr ⟨_, _, rfl, hexNum_toDigits _, rfl⟩)))
  · by_cases hm : b.toNat % 2 ^ signifBits t = 0
    · simp [hm, magBits]
    · simp only [hm, ↓reduceIte, magBits]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, hman⟩)]
  · refine hb.trans ?_
    cases floatNeg (exponBits t) (signifBits t) b.toNat <;> simp

/-- **The reader** returns exactly the bits of a non-finite pattern. -/
theorem floatLitFast_nonfinite :
    Tools.Wast.floatLitFast? t (signedText (floatNeg (exponBits t) (signifBits t) b.toNat)
      (floatMag (exponBits t) (signifBits t) b.toNat)) = some b := by
  rw [mag_nonfinite _ _ _ hexp]
  have hb := bits_eq t b hexp
  have hman : b.toNat % 2 ^ signifBits t < 2 ^ signifBits t := Nat.mod_lt _ (by positivity)
  have hhex : ValuesExamples.hexNumVal? (Nat.toDigits 16 (b.toNat % 2 ^ signifBits t)) =
      some (b.toNat % 2 ^ signifBits t) :=
    ValuesExamples.hexNum_iff.mp (hexNum_toDigits _)
  generalize hm : b.toNat % 2 ^ signifBits t = man at hman hhex hb
  generalize hn : floatNeg (exponBits t) (signifBits t) b.toNat = neg at hb
  unfold Tools.Wast.floatLitFast?
  by_cases hm0 : man = 0
  · subst hm0
    cases neg <;>
      simp [signedText, Tools.Wast.signSplit, ValuesExamples.signCands,
        Tools.Wast.fmagFast?, magBits] <;> exact hb.symm
  · cases neg <;>
      simp [hm0, signedText, String.toList_append, Tools.Wast.signSplit,
        ValuesExamples.signCands, Tools.Wast.fmagFast?, magBits, hhex, hman] <;>
      exact ⟨by omega, by simpa using hb.symm⟩

end Nonfinite

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumNonfinite
