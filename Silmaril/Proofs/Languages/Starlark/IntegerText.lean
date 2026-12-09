module

public import Silmaril.Languages.Starlark.IntegerText.Operational.Defs
import Init.Data.Nat.Lemmas

public section

namespace Silmaril.Proofs.Languages.Starlark.IntegerText

open Silmaril.Languages.Starlark.IntegerText

private theorem shift_weight (base acc digit power : Nat) :
    (base * acc + digit) * power = digit * power + acc * (power * base) := by
  rw [Nat.add_mul]
  ac_rfl

theorem scanDigits_iff (base : Nat) (chars : List Char) (acc result : Nat) :
    scanDigits base chars acc = some result ↔
      ∃ n, DigitsValue base chars n ∧ result = n + acc * base ^ chars.length := by
  induction chars generalizing acc result with
  | nil =>
    constructor
    · simp only [scanDigits, Option.some.injEq]
      intro h
      exact ⟨0, .nil, by simp [h]⟩
    · rintro ⟨_, h, rfl⟩
      cases h
      simp [scanDigits]
  | cons c rest ih =>
    simp only [scanDigits]
    split
    · rename_i valid
      rw [ih]
      constructor
      · rintro ⟨n, digits, rfl⟩
        refine ⟨_, .cons valid digits, ?_⟩
        simp only [List.length_cons, Nat.pow_succ, shift_weight, Nat.add_assoc]
        ac_rfl
      · rintro ⟨_, digits, rfl⟩
        cases digits with
        | cons _ h =>
          refine ⟨_, h, ?_⟩
          simp only [List.length_cons, Nat.pow_succ, shift_weight, Nat.add_assoc]
          ac_rfl
    · rename_i invalid
      constructor
      · intro h; cases h
      · rintro ⟨_, digits, _⟩
        cases digits with
        | cons valid _ => exact (invalid valid).elim

private theorem finish_iff (base : Nat) (chars : List Char) (n : Nat) :
    finishDigits base chars = some n ↔ NonemptyDigits base chars n := by
  cases chars with
  | nil => simp [finishDigits, NonemptyDigits]
  | cons c rest => simp [finishDigits, NonemptyDigits, scanDigits_iff]

private theorem magnitude_iff (base : Nat) (chars : List Char) (n : Nat) :
    magnitude base chars = some n ↔ MagnitudeValue base chars n := by
  by_cases prefixOK : takesPrefix base chars
  · simp only [magnitude, ite_eq_left prefixOK, finish_iff]
    exact ⟨.prefixed prefixOK, fun ran => by cases ran <;> first | contradiction | assumption⟩
  · by_cases auto : autoZeros base chars
    · have allZeros : chars.all (· == '0') = true ↔ ∀ c ∈ chars, c = '0' := by simp
      simp only [magnitude, ite_eq_right prefixOK, ite_eq_left auto]
      by_cases zeros : ∀ c ∈ chars, c = '0'
      · simp only [ite_eq_left (allZeros.mpr zeros), Option.some.injEq]
        exact ⟨fun h => h ▸ .zeros prefixOK auto zeros, fun ran => by cases ran <;> first | contradiction | rfl⟩
      · simp only [ite_eq_right (mt allZeros.mp zeros), reduceCtorEq, false_iff]
        intro ran
        cases ran <;> contradiction
    · simp only [magnitude, ite_eq_right prefixOK, ite_eq_right auto, finish_iff]
      exact ⟨.plain prefixOK auto, fun ran => by cases ran <;> first | contradiction | assumption⟩

theorem readsInteger_iff (base : Nat) (chars : List Char) (value : Int) :
    ReadsInteger base chars value ↔ parse base chars = some value := by
  constructor
  · intro ran
    cases ran with
    | signed s m => simp only [parse, s, (magnitude_iff ..).mpr m, Option.map_some]
  · intro parsed
    cases ss : splitSign chars with
    | mk negative digits =>
      rw [parse, ss] at parsed
      cases result : magnitude base digits with
      | none => simp [result] at parsed
      | some n =>
        simp only [result, Option.map_some, Option.some.injEq] at parsed
        exact parsed ▸ .signed ss ((magnitude_iff ..).mp result)

end Silmaril.Proofs.Languages.Starlark.IntegerText
