module

public import Silmaril.Formats.RFC3339.Defs
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop

public section

namespace Silmaril.Proofs.Formats.RFC3339

open Silmaril.Formats.RFC3339

theorem fractionOfDigits_eq_some_iff (digits : List Char) (fraction : Fraction) :
    Fraction.ofDigits? digits = some fraction ↔ fraction.digits = digits := by
  unfold Fraction.ofDigits?
  split
  · cases fraction
    simp [eq_comm]
  · rename_i invalid
    constructor
    · simp
    · intro h
      exact False.elim (invalid ⟨h ▸ fraction.nonempty, h ▸ fraction.decimal⟩)

private theorem decimal_coefficient_lt (digits : List Char) (decimal : digits.all Char.isDigit = true) :
    Nat.ofDigitChars 10 digits 0 < 10 ^ digits.length := by
  induction digits using List.reverseRecOn with
  | nil => simp
  | append_singleton digits digit ih =>
    have digitsDecimal : digits.all Char.isDigit = true := by
      exact List.all_eq_true.mpr fun c hc => List.all_eq_true.mp decimal c (by simp [hc])
    have isDigit : digit.isDigit := List.all_eq_true.mp decimal digit (by simp)
    have digitBound := (Char.isDigit_iff_toNat.mp isDigit).2
    have prefixBound := ih digitsDecimal
    rw [Nat.ofDigitChars_append, Nat.ofDigitChars_cons, Nat.ofDigitChars_nil]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_succ]
    change digit.toNat ≤ 57 at digitBound
    change 10 * Nat.ofDigitChars 10 digits 0 + (digit.toNat - 48) < 10 ^ digits.length * 10
    omega

theorem fraction_coefficient_lt (fraction : Fraction) :
    fraction.coefficient < 10 ^ fraction.digits.length :=
  decimal_coefficient_lt fraction.digits fraction.decimal

theorem validateLeap_sixty {value : DateTime} (policy : LeapPolicy) (h : value.second.val = 60) :
    value.validateLeap policy = .ok () ↔
      value.isUtcMonthEnd = true ∧ policy value.utcEpochDay = some .insertion := by
  by_cases atEnd : value.isUtcMonthEnd = true
  · cases status : policy value.utcEpochDay with
    | none => simp [DateTime.validateLeap, h, atEnd, status]
    | some adjustment => cases adjustment <;>
        simp [DateTime.validateLeap, LeapAdjustment.lastSecond, h, atEnd, status]
  · simp [DateTime.validateLeap, h, atEnd]

theorem validateLeap_fiftyNine {value : DateTime} (policy : LeapPolicy)
    (h : value.second.val = 59) :
    value.validateLeap policy = .ok () ↔
      value.isUtcMonthEnd = false ∨
        policy value.utcEpochDay = some .ordinary ∨ policy value.utcEpochDay = some .insertion := by
  cases atEnd : value.isUtcMonthEnd
  · simp [DateTime.validateLeap, h, atEnd]
  · cases status : policy value.utcEpochDay with
    | none => simp [DateTime.validateLeap, h, atEnd, status]
    | some adjustment => cases adjustment <;>
        simp [DateTime.validateLeap, LeapAdjustment.lastSecond, h, atEnd, status]

private theorem bind_eq_ok_iff {α β ε : Type} (a : Except ε α) (f : α → Except ε β)
    (value : β) : (a >>= f) = .ok value ↔ ∃ x, a = .ok x ∧ f x = .ok value := by
  cases a <;> simp [Bind.bind, Except.bind]

private def offsetWidth : Offset → Nat
  | .z => 1
  | _ => 6

private theorem parseOffset_length {chars : List Char} {offset : Offset}
    (h : Internal.parseOffset chars = .ok offset) :
    chars.length = offsetWidth offset := by
  unfold Internal.parseOffset at h
  split at h
  next => cases h; rfl
  next => cases h; rfl
  next =>
    split at h
    · cases h
    · simp only [bind_eq_ok_iff] at h
      obtain ⟨hour, _, minute, _, h⟩ := h
      split at h
      · split at h
        · cases h; rfl
        · split at h <;> (cases h; rfl)
      · cases h
  next => cases h

private theorem parseSuffix_length {chars : List Char} {fraction : Option Fraction} {offset : Offset}
    (h : Internal.parseSuffix chars = .ok (fraction, offset)) :
    chars.length = (fraction.elim 0 fun f => 1 + f.digits.length) +
      offsetWidth offset := by
  unfold Internal.parseSuffix at h
  split at h
  next rest =>
    rw [List.span_eq_takeWhile_dropWhile] at h
    dsimp only at h
    split at h
    · rename_i f hf
      simp only [bind_eq_ok_iff] at h
      obtain ⟨o, ho, h⟩ := h
      cases h
      have lengths := congrArg List.length
        (List.takeWhile_append_dropWhile (p := Char.isDigit) (l := rest))
      have digits := (fractionOfDigits_eq_some_iff _ _).mp hf
      simp only [List.length_append] at lengths
      simp only [List.length_cons, Option.elim_some, digits, ← parseOffset_length ho]
      omega
    · cases h
  next =>
    simp only [bind_eq_ok_iff] at h
    obtain ⟨o, ho, h⟩ := h
    cases h
    simpa using parseOffset_length ho

theorem parse_length {input : String} {value : DateTime} (h : parse input = .ok value) :
    input.toList.length = 19 + (value.fraction.elim 0 fun f => 1 + f.digits.length) +
      (match value.offset with | .z => 1 | _ => 6) := by
  unfold parse at h
  generalize input.toList = chars at h ⊢
  unfold Internal.parseChars at h
  split at h
  next =>
    split at h
    · cases h
    · simp only [bind_eq_ok_iff] at h
      obtain ⟨year, _, month, _, day, _, hour, _, minute, _, second, _, ⟨fraction, offset⟩, hs, h⟩ := h
      split at h
      · split at h
        · cases h
          simp only [List.length_cons]
          have length := parseSuffix_length hs
          change _ = 19 + _ + offsetWidth offset
          omega
        · cases h
      · cases h
  next => cases h

end Silmaril.Proofs.Formats.RFC3339
