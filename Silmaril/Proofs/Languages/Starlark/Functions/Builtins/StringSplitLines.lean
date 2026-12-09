module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplitLines.Operational.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem lines_eq {keep : Bool} {current chars : List Char} {lines : List (List Char)}
    (ran : LineFields keep current chars lines) (seen : List (List Char)) :
    collectLines keep current.reverse seen chars = seen.reverse ++ lines := by
  induction ran generalizing seen with
  | done => simp [collectLines]
  | @last current nonempty =>
    cases current with
    | nil => exact (nonempty rfl).elim
    | cons c rest => simp [collectLines]
  | character other _ ih =>
    simpa only [collectLines, ite_eq_right other, List.reverse_append, List.reverse_singleton,
      List.singleton_append] using ih seen
  | @delimiter current rest lines _ ih =>
    cases keep with
    | false => simpa [collectLines, List.reverse_cons] using ih (current :: seen)
    | true =>
      simpa [collectLines, List.reverse_cons] using ih ((current ++ ['\n']) :: seen)

private theorem lines_total (keep : Bool) (current chars : List Char) :
    ∃ lines, LineFields keep current chars lines := by
  induction chars generalizing current with
  | nil =>
    cases current with
    | nil => exact ⟨_, .done⟩
    | cons => exact ⟨_, .last (by simp)⟩
  | cons c rest ih =>
    by_cases delimiter : c = '\n'
    · subst c
      obtain ⟨_, ran⟩ := ih []
      exact ⟨_, .delimiter ran⟩
    · obtain ⟨_, ran⟩ := ih (current ++ [c])
      exact ⟨_, .character delimiter ran⟩

private theorem ends_eq {keepEnds : Option Value} {out : Except Error Bool}
    (ran : LineEnds keepEnds out) : checkedLineEnds keepEnds = out := by
  cases ran with
  | omitted | boolean => rfl
  | @badType value invalid =>
    cases value with
    | scalar value =>
      cases value <;> first | exact (invalid _ rfl).elim | rfl
    | _ => rfl

private theorem ends_total (keepEnds : Option Value) : ∃ out, LineEnds keepEnds out := by
  cases keepEnds with
  | none => exact ⟨_, .omitted⟩
  | some value =>
    cases value with
    | scalar value =>
      cases value <;> first | exact ⟨_, .boolean⟩ | exact ⟨_, .badType (by intro _ eq; cases eq)⟩
    | _ => exact ⟨_, .badType (by intro _ eq; cases eq)⟩

private theorem split_lines_eq {state : State} {text : String} {keepEnds : Option Value}
    {out : Outcome Value} (ran : StringSplitLines state text keepEnds out) :
    stringSplitLinesAt text keepEnds state = out := by
  cases ran with
  | badKeepEnds bad =>
    rw [stringSplitLinesAt, stringSplitLinesQuery, ends_eq bad]
    rfl
  | tooLarge ends fields tooLarge =>
    have lines := lines_eq fields []
    simp only [List.reverse_nil, List.nil_append] at lines
    simp only [stringSplitLinesAt, stringSplitLinesQuery, ends_eq ends, bind, Except.bind,
      lines, checkSequenceSize, ite_eq_right (Nat.not_le.mpr tooLarge)]
    rfl
  | fresh ends fields fits =>
    have lines := lines_eq fields []
    simp only [List.reverse_nil, List.nil_append] at lines
    simp only [stringSplitLinesAt, stringSplitLinesQuery, ends_eq ends, bind, Except.bind,
      lines, checkSequenceSize, ite_eq_left fits]
    rfl

theorem stringSplitLines_iff_stringSplitLinesAt (state : State) (text : String)
    (keepEnds : Option Value) (out : Outcome Value) :
    StringSplitLines state text keepEnds out ↔ stringSplitLinesAt text keepEnds state = out := by
  constructor
  · exact split_lines_eq
  · intro eq
    suffices ∃ reached, StringSplitLines state text keepEnds reached by
      obtain ⟨_, ran⟩ := this
      exact ((split_lines_eq ran).symm.trans eq) ▸ ran
    obtain ⟨bound, ends⟩ := ends_total keepEnds
    cases bound with
    | error => exact ⟨_, .badKeepEnds ends⟩
    | ok keep =>
      obtain ⟨lines, ran⟩ := lines_total keep [] text.toList
      by_cases fits : lines.length ≤ sequenceSizeLimit
      · exact ⟨_, .fresh ends ran fits⟩
      · exact ⟨_, .tooLarge ends ran (Nat.lt_of_not_ge fits)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
