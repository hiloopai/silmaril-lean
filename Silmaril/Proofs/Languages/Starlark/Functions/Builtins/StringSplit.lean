module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplit.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSplit.Fields

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem results_eq {kind : StringSplit} {text : String} {sep : Option String} {count : Int}
    {out : Except Error (List Value)} (ran : SplitResults kind text sep count out) :
    checkedSplitFields kind text sep count = out := by
  cases ran with
  | capacity reaches =>
    rw [checkedSplitFields.eq_def, ite_eq_left reaches]
    rfl
  | tooLarge allowed fields tooLarge =>
    rw [contents_checked allowed fields, checkSequenceSize, ite_eq_right (Nat.not_le.mpr tooLarge)]
    rfl
  | fields allowed fields fits =>
    rw [contents_checked allowed fields, checkSequenceSize, ite_eq_left fits]
    rfl

private theorem results_total (kind : StringSplit) (text : String) (sep : Option String) (count : Int)
    (admitted : sep ≠ some "") : ∃ out, SplitResults kind text sep count out := by
  by_cases exceeds : splitCapacityOverflows kind sep count
  · exact ⟨_, .capacity exceeds⟩
  obtain ⟨fields, ran⟩ := contents_total kind text count sep admitted
  by_cases fits : fields.length ≤ sequenceSizeLimit
  · exact ⟨_, .fields exceeds ran fits⟩
  · exact ⟨_, .tooLarge exceeds ran (Nat.lt_of_not_ge fits)⟩

private theorem count_eq {value : Option Value} {out : Except Error Int} (ran : SplitCounts value out) :
    checkedSplitCount value = out := by
  cases ran with
  | omitted => rfl
  | @badType value invalid =>
    cases value with
    | scalar v => cases v <;> first | exact (invalid _ rfl).elim | rfl
    | _ => rfl
  | overflow invalid => simp [checkedSplitCount, checkedNativeMethodInt, invalid]
  | integer valid => simp [checkedSplitCount, checkedNativeMethodInt, valid]

private theorem count_total (value : Option Value) : ∃ out, SplitCounts value out := by
  cases value with
  | none => exact ⟨_, .omitted⟩
  | some value =>
    cases value with
    | scalar v =>
      cases v with
      | int n =>
        by_cases fits : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807
        · exact ⟨_, .integer fits⟩
        · exact ⟨_, .overflow fits⟩
      | _ => exact ⟨_, .badType (by intro _ eq; cases eq)⟩
    | _ => exact ⟨_, .badType (by intro _ eq; cases eq)⟩

private theorem separator_eq {value : Option Value} {out : Except Error (Option String)}
    (ran : SplitSeparators value out) : checkedSplitSeparator value = out := by
  cases ran with
  | omitted | noneValue | empty => rfl
  | explicit valid => simp [checkedSplitSeparator, valid]
  | @badType value notNone notString =>
    cases value with
    | scalar v => cases v <;> first | exact (notNone rfl).elim | rfl
    | string text => exact (notString text rfl).elim
    | _ => rfl

private theorem separator_total (value : Option Value) : ∃ out, SplitSeparators value out := by
  cases value with
  | none => exact ⟨_, .omitted⟩
  | some value =>
    cases value with
    | scalar v =>
      cases v with
      | none => exact ⟨_, .noneValue⟩
      | _ => exact ⟨_, .badType (by intro eq; cases eq) (by intro _ eq; cases eq)⟩
    | string sep =>
      by_cases empty : sep = ""
      · subst sep
        exact ⟨_, .empty⟩
      · exact ⟨_, .explicit empty⟩
    | _ => exact ⟨_, .badType (by intro eq; cases eq) (by intro _ eq; cases eq)⟩

private theorem admitted_separator {value : Option Value} {sep : Option String}
    (ran : SplitSeparators value (.ok sep)) : sep ≠ some "" := by
  cases ran with
  | omitted | noneValue => decide
  | explicit valid => simpa using valid

private theorem query_eq {kind : StringSplit} {text : String} {sep count : Option Value}
    {out : Except Error (List Value)} (ran : StringSplitQueries kind text sep count out) :
    stringSplitQuery kind text sep count = out := by
  cases ran with
  | countError converted => simp [stringSplitQuery, bind, Except.bind, count_eq converted]
  | separatorError converted separator =>
    simp [stringSplitQuery, bind, Except.bind, count_eq converted, separator_eq separator]
  | checked converted separator result =>
    simp [stringSplitQuery, bind, Except.bind, count_eq converted, separator_eq separator, results_eq result]

private theorem query_total (kind : StringSplit) (text : String) (sep count : Option Value) :
    ∃ out, StringSplitQueries kind text sep count out := by
  obtain ⟨converted, conversion⟩ := count_total count
  cases converted with
  | error => exact ⟨_, .countError conversion⟩
  | ok n =>
    obtain ⟨result, separator⟩ := separator_total sep
    cases result with
    | error => exact ⟨_, .separatorError conversion separator⟩
    | ok result =>
      obtain ⟨out, fields⟩ := results_total kind text result n (admitted_separator separator)
      exact ⟨out, .checked conversion separator fields⟩

theorem stringSplits_iff_stringSplitAt (state : State) (kind : StringSplit) (text : String)
    (sep count : Option Value) (out : Outcome Value) :
    StringSplits state kind text sep count out ↔ stringSplitAt kind text sep count state = out := by
  constructor
  · intro ran
    cases ran with
    | failed failed => rw [stringSplitAt, query_eq failed]; rfl
    | fresh packed => rw [stringSplitAt, query_eq packed]; rfl
  · intro eq
    rw [← eq, stringSplitAt]
    obtain ⟨result, ran⟩ := query_total kind text sep count
    rw [query_eq ran]
    cases result with
    | error => exact .failed ran
    | ok fields => exact .fresh ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
