module

public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Defs
public import Silmaril.Wasm.Tools.Wast.Json.Thms
public import Silmaril.Wasm.Text.Core.FunctionalTypes
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Lane.Defs
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! # Proofs: the decompiler's integer spelling reads back as the same bits -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal

open Silmaril.Formats.SExpEncoding.Wat Silmaril.Wasm.Text
open Silmaril.Wasm.Wax.Full.Decompile.Literal

theorem digitChar_range {d : Nat} (h : d < 10) :
    ('0' ≤ d.digitChar ∧ d.digitChar ≤ '9') ∧ d.digitChar.toNat - '0'.toNat = d := by
  interval_cases d
  · rw [show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 2 = '2' from Nat.digitChar_eq_two.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 3 = '3' from Nat.digitChar_eq_three.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 4 = '4' from Nat.digitChar_eq_four.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 5 = '5' from Nat.digitChar_eq_five.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 6 = '6' from Nat.digitChar_eq_six.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 7 = '7' from Nat.digitChar_eq_seven.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 8 = '8' from Nat.digitChar_eq_eight.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]
  · rw [show Nat.digitChar 9 = '9' from Nat.digitChar_eq_nine.mpr rfl]
    refine ⟨⟨?_, ?_⟩, rfl⟩ <;> simp [Char.le_def]

theorem num_toDigits : ∀ n : Nat, Num (Nat.toDigits 10 n) n
  | n => by
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      have := Num.one (digitChar_range h).1
      rwa [(digitChar_range h).2] at this
    · rename_i h
      have ih := num_toDigits (n / 10)
      have hd := digitChar_range (Nat.mod_lt n (show 10 > 0 by decide))
      have := Num.snoc ih hd.1
      rwa [hd.2, Nat.div_add_mod] at this
  termination_by n => n
  decreasing_by omega

theorem un_repr {N n : Nat} (h : n < 2 ^ N) : UN N (toString n).toList n :=
  ⟨.inl (by simpa [Nat.toList_repr] using num_toDigits n), h⟩

/-- The magnitude of a signed `N`-bit value is below `2 ^ N`. -/
theorem natAbs_toInt_lt {N : Nat} (hN : 0 < N) (b : BitVec N) : b.toInt.natAbs < 2 ^ N := by
  have h1 := BitVec.le_toInt b
  have h2 := BitVec.toInt_lt (x := b)
  have h3 : (2 : Int) ^ (N - 1) < 2 ^ N := pow_lt_pow_right₀ (by decide) (by omega)
  have h4 : ((2 ^ N : Nat) : Int) = (2 : Int) ^ N := by push_cast; rfl
  have h4' : ((2 : Nat) : Int) ^ N = (2 : Int) ^ N := by norm_num
  have h5 : (0 : Int) < 2 ^ (N - 1) := by positivity
  omega

theorem in_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) : IN N (intSpelling b).toList b := by
  right
  refine ⟨b.toInt, ?_, BitVec.ofInt_toInt.symm⟩
  unfold intSpelling
  split
  · rename_i hneg
    refine ⟨['-'], (toString (-b.toInt).toNat).toList, -1, (-b.toInt).toNat, by simp,
      by simp [SignChars], un_repr ?_, by omega, BitVec.le_toInt b, BitVec.toInt_lt⟩
    have := natAbs_toInt_lt hN b
    omega
  · rename_i hpos
    refine ⟨[], (toString b.toInt.toNat).toList, 1, b.toInt.toNat, by simp,
      by simp [SignChars], un_repr ?_, by omega, BitVec.le_toInt b, BitVec.toInt_lt⟩
    have := natAbs_toInt_lt hN b
    omega

/-- **Readback.** The resolver reads the decompiler's spelling of an `N`-bit constant as its
bits. -/
theorem intLit_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    Silmaril.Wasm.Tools.Wast.intLit? N (intSpelling b) = some b := by
  have hin := in_intSpelling hN b
  unfold Silmaril.Wasm.Tools.Wast.intLit?
  cases hc : (ValuesExamples.inCands N (intSpelling b).toList) with
  | nil => have := ValuesExamples.in_iff.mp hin; rw [hc] at this; simp at this
  | cons c cs =>
    have hc' : IN N (intSpelling b).toList c :=
      ValuesExamples.in_iff.mpr (by rw [hc]; exact List.mem_cons_self)
    simp [Core.in_functional hc' hin]

theorem intBits_intSpelling {N : Nat} (hN : 0 < N) (b : BitVec N) :
    Silmaril.Wasm.Wax.Full.Resolve.intBits N (intSpelling b) = .ok b.toNat := by
  simp [Silmaril.Wasm.Wax.Full.Resolve.intBits, intLit_intSpelling hN b, pure, Except.pure]

/-! ## The lowering's literal reader -/

open Silmaril.Wasm.Wax.Full.Elab

theorem digitVal_digitChar {d : Nat} (h : d < 10) : Literal.digitVal d.digitChar = some d := by
  interval_cases d
  · rw [show Nat.digitChar 0 = '0' from Nat.digitChar_eq_zero.mpr rfl]; rfl
  · rw [show Nat.digitChar 1 = '1' from Nat.digitChar_eq_one.mpr rfl]; rfl
  · rw [show Nat.digitChar 2 = '2' from Nat.digitChar_eq_two.mpr rfl]; rfl
  · rw [show Nat.digitChar 3 = '3' from Nat.digitChar_eq_three.mpr rfl]; rfl
  · rw [show Nat.digitChar 4 = '4' from Nat.digitChar_eq_four.mpr rfl]; rfl
  · rw [show Nat.digitChar 5 = '5' from Nat.digitChar_eq_five.mpr rfl]; rfl
  · rw [show Nat.digitChar 6 = '6' from Nat.digitChar_eq_six.mpr rfl]; rfl
  · rw [show Nat.digitChar 7 = '7' from Nat.digitChar_eq_seven.mpr rfl]; rfl
  · rw [show Nat.digitChar 8 = '8' from Nat.digitChar_eq_eight.mpr rfl]; rfl
  · rw [show Nat.digitChar 9 = '9' from Nat.digitChar_eq_nine.mpr rfl]; rfl

theorem digitChar_ne_underscore {d : Nat} (h : d < 10) : d.digitChar ≠ '_' := by
  intro he
  have := (digitChar_range h).1.2
  rw [he] at this
  exact absurd this (by decide)

/-- The decimal step of `Literal.digits 10`. -/
def step (acc : Nat) (c : Char) : Option Nat :=
  (Literal.digitVal c).bind fun d => if d < 10 then some (acc * 10 + d) else none

theorem fold_toDigits (n : Nat) : (Nat.toDigits 10 n).foldlM step 0 = some n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i h
      simp [step, digitVal_digitChar h, h]
    · rename_i h
      have hd : n % 10 < 10 := Nat.mod_lt n (by decide)
      rw [List.foldlM_append, ih (n / 10) (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil, step,
        digitVal_digitChar hd, hd, ite_true]
      congr 1
      omega

theorem filter_toDigits (n : Nat) : (Nat.toDigits 10 n).filter (· != '_') = Nat.toDigits 10 n := by
  rw [List.filter_eq_self]
  intro c hc
  have hdig := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact absurd hdig (by decide)

theorem digits_toDigits (n : Nat) : Literal.digits 10 (Nat.toDigits 10 n) = some n := by
  unfold Literal.digits
  rw [filter_toDigits]
  simp only [List.isEmpty_iff, Nat.toDigits_ne_nil, ↓reduceIte]
  exact fold_toDigits n

/-- **The lowering reads the decimal spelling back.** -/
theorem int64_repr {n : Nat} (h : n < 2 ^ 64) : Literal.int64? (toString n) = some n := by
  have hx : ∀ r, Nat.toDigits 10 n ≠ '0' :: 'x' :: r := by
    intro r he
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (c := 'x') (by decide) (by decide) (by rw [he]; simp)
    exact absurd this (by decide)
  have hX : ∀ r, Nat.toDigits 10 n ≠ '0' :: 'X' :: r := by
    intro r he
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (c := 'X') (by decide) (by decide) (by rw [he]; simp)
    exact absurd this (by decide)
  unfold Literal.int64?
  have hl : (toString n).toList = Nat.toDigits 10 n := Nat.toList_repr
  split
  · rename_i r he; exact absurd (hl ▸ he) (hx r)
  · rename_i r he; exact absurd (hl ▸ he) (hX r)
  · rw [hl, digits_toDigits]
    simp only [Option.bind_some]
    split
    · rfl
    · omega

/-- The decompiler's negative literals are folded into one constant by the lowering:
`negFits N` holds for the magnitude of every negative `N`-bit value. -/
theorem negFits_neg {N : Nat} (hN : 0 < N) (hN64 : N ≤ 64) (b : BitVec N) (hneg : b.toInt < 0) :
    Silmaril.Wasm.Wax.Full.Lower.negFits N (toString (-b.toInt).toNat) = true := by
  have h1 := BitVec.le_toInt b
  have hb : (-b.toInt).toNat ≤ 2 ^ (N - 1) := by
    have h4 : ((2 ^ (N - 1) : Nat) : Int) = (2 : Int) ^ (N - 1) := by push_cast; rfl
    omega
  have hlt : (-b.toInt).toNat < 2 ^ 64 :=
    lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by decide) (by omega))
  have hr : Literal.int64? (toString (-b.toInt).toNat) = some (-b.toInt).toNat := int64_repr hlt
  unfold Silmaril.Wasm.Wax.Full.Lower.negFits
  rw [hr]
  exact decide_eq_true hb


end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal
