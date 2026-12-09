module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCase
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCaseConversion.Unicode
import Init.Data.String.Lemmas.Iterate

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem step_eq {kind : StringCaseConversion} {previous following : Bool} {c emitted : Char}
    (ran : CaseConversionSteps kind previous c following emitted) :
    caseConversionStep kind previous c = (following, emitted) := by
  cases ran with
  | lower mapped | upper mapped | capitalizeFirst mapped | capitalizeRest mapped =>
    simp [caseConversionStep, (mapsSimpleCase_iff_mapSimpleCase ..).mp mapped]
  | titleStart mapped reads | titleRest mapped reads =>
    simp [caseConversionStep, (mapsSimpleCase_iff_mapSimpleCase ..).mp mapped, (caseScalarMask_eq_iff ..).mpr reads]

private theorem steps_step (kind : StringCaseConversion) (previous : Bool) (c : Char) :
    CaseConversionSteps kind previous c (caseConversionStep kind previous c).1
      (caseConversionStep kind previous c).2 := by
  have mapped (mapping : SimpleCaseMapping) := (mapsSimpleCase_iff_mapSimpleCase mapping c _).mpr rfl
  have reads (emitted : Char) := (caseScalarMask_eq_iff emitted _).mp rfl
  cases kind with
  | lower => exact .lower (mapped .lower)
  | upper => exact .upper (mapped .upper)
  | capitalize =>
    cases previous
    · exact .capitalizeFirst (mapped .title)
    · exact .capitalizeRest (mapped .lower)
  | title =>
    cases previous
    · exact .titleStart (mapped .title) (reads _)
    · exact .titleRest (mapped .lower) (reads _)

private theorem converts_total (kind : StringCaseConversion) (previous : Bool) (chars : List Char) :
    ∃ output, ConvertsCaseScalars kind previous chars output := by
  induction chars generalizing previous with
  | nil => exact ⟨[], .done⟩
  | cons c rest ih =>
    have step := steps_step kind previous c
    obtain ⟨_, tail⟩ := ih (caseConversionStep kind previous c).1
    exact ⟨_, .next step tail⟩

private theorem fold_eq {α : Type} {kind : StringCaseConversion} {previous : Bool}
    {chars output : List Char} (ran : ConvertsCaseScalars kind previous chars output)
    (add : α → Char → α) (initial : α) :
    (chars.foldl (caseConversionFoldStep kind add) (previous, initial)).2 = output.foldl add initial := by
  induction ran generalizing initial with
  | done => rfl
  | next step _ ih =>
    simp only [List.foldl_cons, caseConversionFoldStep, step_eq step]
    exact ih _

private theorem bytes_of_chars (chars : List Char) :
    (String.ofList chars).utf8ByteSize = (chars.map Char.utf8Size).sum := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    have appended := String.ofList_append (l₁ := [c]) (l₂ := rest)
    rw [List.singleton_append] at appended
    rw [appended, ← String.singleton_eq_ofList, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih]
    rfl

private theorem count_fold (chars : List Char) (initial : Nat) :
    chars.foldl (fun n c => n + c.utf8Size) initial = initial + (chars.map Char.utf8Size).sum := by
  induction chars generalizing initial with
  | nil => simp
  | cons c rest ih => simp [ih, Nat.add_assoc]

private theorem reverse_fold (chars initial : List Char) :
    chars.foldl (fun cs c => c :: cs) initial = chars.reverse ++ initial := by
  induction chars generalizing initial with
  | nil => simp
  | cons c rest ih => simp [ih, List.reverse_cons, List.append_assoc]

private theorem size_eq {kind : StringCaseConversion} {text : String} {out : List Char}
    (ran : ConvertsCaseScalars kind false text.toList out) :
    caseConversionByteSize kind text = (String.ofList out).utf8ByteSize := by
  rw [caseConversionByteSize, String.foldl_eq_foldl_toList, fold_eq ran, count_fold, Nat.zero_add, bytes_of_chars]

private theorem render_eq {kind : StringCaseConversion} {text : String} {out : List Char}
    (ran : ConvertsCaseScalars kind false text.toList out) :
    String.ofList ((text.foldl (caseConversionFoldStep kind (fun cs c => c :: cs)) (false, [])).2.reverse) =
      String.ofList out := by
  rw [String.foldl_eq_foldl_toList, fold_eq ran, reverse_fold, List.append_nil, List.reverse_reverse]

private theorem conversion_eq {state : State} {kind : StringCaseConversion} {text : String} {out : Outcome Value}
    (ran : StringCaseConversions state kind text out) : stringCaseConversionAt kind text state = out := by
  cases ran with
  | tooLarge scan large =>
    rw [stringCaseConversionAt, stringCaseConversionQuery, size_eq scan, checkSequenceSize,
      ite_eq_right (Nat.not_le.mpr large)]
    rfl
  | converted scan fits =>
    rw [stringCaseConversionAt, stringCaseConversionQuery, size_eq scan, checkSequenceSize,
      ite_eq_left fits]
    simp only [bind, Except.bind, render_eq scan]
    rfl

theorem stringCaseConversions_iff_stringCaseConversionAt (state : State) (kind : StringCaseConversion)
    (text : String) (out : Outcome Value) :
    StringCaseConversions state kind text out ↔ stringCaseConversionAt kind text state = out := by
  constructor
  · exact conversion_eq
  · intro eq
    suffices ∃ reached, StringCaseConversions state kind text reached by
      obtain ⟨_, ran⟩ := this
      exact ((conversion_eq ran).symm.trans eq) ▸ ran
    obtain ⟨output, ran⟩ := converts_total kind false text.toList
    by_cases fits : (String.ofList output).utf8ByteSize ≤ sequenceSizeLimit
    · exact ⟨_, .converted ran fits⟩
    · exact ⟨_, .tooLarge ran (Nat.lt_of_not_ge fits)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
