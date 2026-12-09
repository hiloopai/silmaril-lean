module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringReplace.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringReplace.Rendering
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem size_checked {source old new : String} {count : Int} {sites : List Nat} {bytes : ByteArray}
    (planned : ReplacementSites source old count sites)
    (rendered : ReplacementBytes source.toUTF8 new.toUTF8 old.toUTF8.size 0 sites bytes) :
    bytes.IsValidUTF8 ∧
      replacementByteSize source.toUTF8.size old.toUTF8.size new.toUTF8.size 0 0 sites = bytes.size := by
  simpa only [Nat.zero_add] using rendering_valid_size (sites_valid planned) (by simp) rendered 0

private theorem result_eq {source old new : String} {count : Int} {out : Except Error Value}
    (ran : StringReplaceResults source old new count out) : stringReplaceResult source old new count = out := by
  cases ran with
  | unchanged guard =>
    rw [stringReplaceResult, ite_eq_left guard]
    rfl
  | miss nonzero different planned =>
    simp [stringReplaceResult, nonzero, different, sites_eq planned]
    rfl
  | @tooLarge sites bytes nonzero different nonempty planned rendered rejected =>
    have active : ¬ (count = 0 ∨ old = new) := fun guard => guard.elim nonzero different
    have present : sites.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
    simp only [stringReplaceResult, ite_eq_right active, sites_eq planned, present, Bool.false_eq_true, ite_false,
      (size_checked planned rendered).2, checkSequenceSize, ite_eq_right (Nat.not_le.mpr rejected), bind, Except.bind]
  | @replaced sites result nonzero different nonempty planned rendered accepted =>
    have active : ¬ (count = 0 ∨ old = new) := fun guard => guard.elim nonzero different
    have present : sites.isEmpty = false := List.isEmpty_eq_false_iff.mpr nonempty
    simp only [stringReplaceResult, ite_eq_right active, sites_eq planned, present, Bool.false_eq_true, ite_false,
      (size_checked planned rendered).2, checkSequenceSize, ite_eq_left accepted, bind, Except.bind,
      render_eq rendered, ByteArray.empty_append, decodeString, fromUTF8?_of_encoding (text := result) rfl]

private theorem result_total (source old new : String) (count : Int) :
    ∃ out, StringReplaceResults source old new count out := by
  by_cases unchanged : count = 0 ∨ old = new
  · exact ⟨_, .unchanged unchanged⟩
  have nonzero : count ≠ 0 := fun eq => unchanged (.inl eq)
  have different : old ≠ new := fun eq => unchanged (.inr eq)
  obtain ⟨sites, planned⟩ := sites_total source old count
  by_cases empty : sites = []
  · subst sites
    exact ⟨_, .miss nonzero different planned⟩
  obtain ⟨bytes, rendered⟩ := render_total source.toUTF8 new.toUTF8 old.toUTF8.size 0 sites
  by_cases fits : bytes.size ≤ sequenceSizeLimit
  · let result := String.fromUTF8 bytes (size_checked planned rendered).1
    exact ⟨.ok (.string result), .replaced nonzero different empty planned rendered fits⟩
  · exact ⟨_, .tooLarge nonzero different empty planned rendered (Nat.lt_of_not_ge fits)⟩

private theorem count_eq {value : Option Value} {out : Except Error Int} (ran : ReplaceCounts value out) :
    checkedReplaceCount value = out := by
  cases ran with
  | omitted => rfl
  | @wrongType value invalid =>
    cases value with
    | scalar v => cases v <;> first | exact (invalid _ rfl).elim | rfl
    | _ => rfl
  | overflow invalid => simp [checkedReplaceCount, checkedNativeMethodInt, invalid]
  | integer valid => simp [checkedReplaceCount, checkedNativeMethodInt, valid]

private theorem count_total (value : Option Value) : ∃ out, ReplaceCounts value out := by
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
      | _ => exact ⟨_, .wrongType (by intro _ eq; cases eq)⟩
    | _ => exact ⟨_, .wrongType (by intro _ eq; cases eq)⟩

private theorem query_eq {source : String} {old new : Value} {count : Option Value} {out : Except Error Value}
    (ran : StringReplaceQueries source old new count out) : stringReplaceQuery source old new count = out := by
  cases ran with
  | oldType invalid => cases old <;> first | exact (invalid _ rfl).elim | rfl
  | newType invalid => cases new <;> first | exact (invalid _ rfl).elim | rfl
  | countError failed => simp [stringReplaceQuery, bind, Except.bind, count_eq failed]
  | checked converted result => simp [stringReplaceQuery, bind, Except.bind, count_eq converted, result_eq result]

private theorem query_total (source : String) (old new : Value) (count : Option Value) :
    ∃ out, StringReplaceQueries source old new count out := by
  cases old with
  | string old =>
    cases new with
    | string new =>
      obtain ⟨converted, ran⟩ := count_total count
      cases converted with
      | error => exact ⟨_, .countError ran⟩
      | ok n =>
        obtain ⟨out, result⟩ := result_total source old new n
        exact ⟨out, .checked ran result⟩
    | _ => exact ⟨_, .newType (by intro _ eq; cases eq)⟩
  | _ => exact ⟨_, .oldType (by intro _ eq; cases eq)⟩

theorem stringReplaces_iff_stringReplaceAt (state : State) (source : String) (old new : Value)
    (count : Option Value) (out : Outcome Value) :
    StringReplaces state source old new count out ↔ stringReplaceAt source old new count state = out := by
  constructor
  · rintro ⟨ran⟩
    rw [stringReplaceAt, query_eq ran]
  · intro eq
    rw [← eq, stringReplaceAt]
    obtain ⟨_, ran⟩ := query_total source old new count
    rw [query_eq ran]
    exact .checked ran

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
