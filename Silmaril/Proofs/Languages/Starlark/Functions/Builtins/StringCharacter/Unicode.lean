module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode.Tables
import Init.Omega

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

private theorem labelled_bounds {α : Type} {ranges : ScalarIntervalTree α} {lower upper code : Nat}
    {value : α} (wf : ranges.WellFormed lower upper) (covered : ranges.HasLabel code value) :
    lower ≤ code ∧ code < upper := by
  induction ranges generalizing lower upper with
  | empty => exact covered.elim
  | interval first last label left right leftIH rightIH =>
    rcases wf with ⟨lowerBound, ordered, upperBound, leftWF, rightWF⟩
    rcases covered with here | onLeft | onRight
    · omega
    · have bounds := leftIH leftWF onLeft
      omega
    · have bounds := rightIH rightWF onRight
      omega

theorem lookup_eq_some_iff_hasLabel {α : Type} {ranges : ScalarIntervalTree α} {lower upper : Nat}
    (wf : ranges.WellFormed lower upper) (code : Nat) (value : α) :
    ranges.lookup code = some value ↔ ranges.HasLabel code value := by
  induction ranges generalizing lower upper with
  | empty => simp [ScalarIntervalTree.lookup, ScalarIntervalTree.HasLabel]
  | interval first last label left right leftIH rightIH =>
    rcases wf with ⟨_, ordered, _, leftWF, rightWF⟩
    change (if code < first then left.lookup code else if last < code then right.lookup code else some label) =
      some value ↔ (first ≤ code ∧ code ≤ last ∧ label = value) ∨
        left.HasLabel code value ∨ right.HasLabel code value
    by_cases before : code < first
    · rw [ite_eq_left before, leftIH leftWF]
      refine ⟨fun covered => .inr (.inl covered), ?_⟩
      rintro (here | onLeft | onRight)
      · omega
      · exact onLeft
      · have bounds := labelled_bounds rightWF onRight
        omega
    · rw [ite_eq_right before]
      by_cases after : last < code
      · rw [ite_eq_left after, rightIH rightWF]
        refine ⟨fun covered => .inr (.inr covered), ?_⟩
        rintro (here | onLeft | onRight)
        · omega
        · have bounds := labelled_bounds leftWF onLeft
          omega
        · exact onRight
      · rw [ite_eq_right after, Option.some.injEq]
        refine ⟨fun equal => .inl ⟨by omega, by omega, equal⟩, ?_⟩
        rintro (⟨_, _, equal⟩ | onLeft | onRight)
        · exact equal
        · have bounds := labelled_bounds leftWF onLeft
          omega
        · have bounds := labelled_bounds rightWF onRight
          omega

theorem contains_iff_covers {ranges : ScalarRanges} {lower upper : Nat}
    (wf : ranges.WellFormed lower upper) (code : Nat) : ranges.contains code = true ↔ ranges.Covers code := by
  rw [ScalarRanges.contains, ScalarRanges.Covers, ← lookup_eq_some_iff_hasLabel wf]
  cases ranges.lookup code with
  | none => simp
  | some value => cases value; simp

private theorem letter_wellFormed : unicodeLetterRanges.WellFormed 0 0x110000 := by decide

private theorem digit_wellFormed : unicodeDecimalDigitRanges.WellFormed 0 0x110000 := by decide

theorem unicodeLetter_contains (code : Nat) :
    unicodeLetterRanges.contains code = true ↔ unicodeLetterRanges.Covers code :=
  contains_iff_covers letter_wellFormed code

theorem unicodeDecimalDigit_contains (code : Nat) :
    unicodeDecimalDigitRanges.contains code = true ↔ unicodeDecimalDigitRanges.Covers code :=
  contains_iff_covers digit_wellFormed code

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
