module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSplit.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringReplace.Sites
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem space_eq {budget : Option Nat} {current rest : List Char} {fields : List (List Char)}
    (ran : SpaceFields budget current rest fields) (seen : List (List Char)) :
    collectSpaceFields budget current.reverse seen rest = seen.reverse ++ fields := by
  induction ran generalizing seen with
  | done => simp [collectSpaceFields]
  | last present => simp [collectSpaceFields, present]
  | leading space _ ih =>
    simp [collectSpaceFields, space]
    exact ih seen
  | character other _ ih =>
    simpa [collectSpaceFields, other, List.reverse_append] using ih seen
  | @separated budget c current rest fields space present active following ih =>
    simp [collectSpaceFields, space, present, active]
    simpa [List.reverse_cons, List.append_assoc] using ih (current :: seen)
  | remainder space present =>
    simp [collectSpaceFields, space, present, List.reverse_cons]

private theorem space_total (rest : List Char) (budget : Option Nat) (current : List Char) :
    ∃ fields, SpaceFields budget current rest fields := by
  induction rest generalizing budget current with
  | nil =>
    by_cases empty : current = []
    · subst current
      exact ⟨[], .done⟩
    · exact ⟨[current], .last empty⟩
  | cons c rest ih =>
    by_cases space : IsSplitSpace c
    · by_cases empty : current = []
      · subst current
        obtain ⟨fields, following⟩ := ih budget []
        exact ⟨fields, .leading space following⟩
      · by_cases spent : budget = some 0
        · subst budget
          exact ⟨_, .remainder space empty⟩
        · obtain ⟨fields, following⟩ := ih (budget.map (· - 1)) []
          exact ⟨_, .separated space empty spent following⟩
    · obtain ⟨fields, following⟩ := ih budget (current ++ [c])
      exact ⟨fields, .character space following⟩

private theorem bytes_eq {source : ByteArray} {width cursor : Nat} {sites : List Nat} {fields : List ByteArray}
    (ran : SplitByteFields source width cursor sites fields) (seen : List ByteArray) :
    sliceSplitFields source width cursor seen sites = seen.reverse ++ fields := by
  induction ran generalizing seen with
  | last => simp [sliceSplitFields]
  | field _ ih => simp [sliceSplitFields, ih, List.reverse_cons, List.append_assoc]

private theorem bytes_length {source : ByteArray} {width cursor : Nat} {sites : List Nat} {fields : List ByteArray}
    (ran : SplitByteFields source width cursor sites fields) : fields.length = sites.length + 1 := by
  induction ran with
  | last => rfl
  | field _ ih => simp [ih]

private theorem bytes_total (source : ByteArray) (width cursor : Nat) (sites : List Nat) :
    ∃ fields, SplitByteFields source width cursor sites fields := by
  induction sites generalizing cursor with
  | nil => exact ⟨_, .last⟩
  | cons offset rest ih =>
    obtain ⟨fields, following⟩ := ih (offset + width)
    exact ⟨_, .field following⟩

private theorem sites_drop {source : String} {width cursor : Nat} {sites : List Nat}
    (valid : ValidReplacementSites source width cursor sites) (drop : Nat) :
    ValidReplacementSites source width cursor (sites.drop drop) := by
  induction valid generalizing drop with
  | done =>
    rw [List.drop_nil]
    exact .done
  | @next cursor offset sites ordered first last following ih =>
    cases drop with
    | zero => exact .next ordered first last following
    | succ n =>
      change ValidReplacementSites source width cursor (sites.drop n)
      exact sites_weaken (by omega) (ih n)

private theorem retained_valid {kind : StringSplit} {text sep : String} {count : Int} {sites : List Nat}
    (planned : ReplacementSites text sep (if kind = .left then count else -1) sites) :
    ValidReplacementSites text sep.toUTF8.size 0 (retainSplitSites kind count sites) := by
  have valid := sites_valid planned
  cases kind with
  | left => exact valid
  | right =>
    unfold retainSplitSites
    cases replacementBudget count with
    | none => exact valid
    | some _ => exact sites_drop valid _

private theorem text_fields {text : String} {width cursor : Nat} {sites : List Nat} {fields : List ByteArray}
    (valid : ValidReplacementSites text width cursor sites)
    (start : (String.Pos.Raw.mk cursor).IsValid text)
    (ran : SplitByteFields text.toUTF8 width cursor sites fields) :
    ∃ strings : List String, strings.map String.toUTF8 = fields := by
  induction valid generalizing fields with
  | done =>
    cases ran
    exact ⟨[String.fromUTF8 _ start.isValidUTF8_extract_utf8ByteSize], rfl⟩
  | @next cursor offset sites ordered first last following ih =>
    cases ran with
    | field reached =>
      have gap : (text.toUTF8.extract cursor offset).IsValidUTF8 :=
        (String.Pos.Raw.isValidUTF8_extract_iff ⟨cursor⟩ ⟨offset⟩ ordered first.le_rawEndPos).mpr (.inr ⟨start, first⟩)
      obtain ⟨strings, encoded⟩ := ih last reached
      exact ⟨String.fromUTF8 _ gap :: strings, by simp only [List.map_cons, encoded]; rfl⟩

private theorem decode_fields (fields : List String) :
    (fields.map String.toUTF8).mapM (fun bytes => decodeString bytes .invalidSplitUTF8) =
      .ok (fields.map Value.string) := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    have head : decodeString field.toUTF8 .invalidSplitUTF8 = .ok (.string field) := by
      simp only [decodeString, fromUTF8?_of_encoding (text := field) rfl]
    simp only [List.map_cons, List.mapM_cons, bind, Except.bind, head, ih]
    rfl

theorem contents_checked {kind : StringSplit} {text : String} {sep : Option String} {count : Int}
    {fields : List String} (allowed : ¬ splitCapacityOverflows kind sep count)
    (ran : SplitContents kind text count sep fields) :
    checkedSplitFields kind text sep count =
      (checkSequenceSize fields.length).map (fun _ => fields.map Value.string) := by
  cases ran with
  | whitespaceLeft direction read =>
    subst kind
    have scanned := space_eq read []
    simp only [List.reverse_nil, List.nil_append] at scanned
    simp only [checkedSplitFields, ite_eq_right allowed, whitespaceSplitFields, scanned, List.length_map, List.map_map]
    cases checkSequenceSize _ <;> rfl
  | whitespaceRight direction read =>
    subst kind
    have scanned := space_eq read []
    simp only [List.reverse_nil, List.nil_append] at scanned
    simp only [checkedSplitFields, ite_eq_right allowed, whitespaceSplitFields, scanned, List.length_map, List.map_map]
    cases checkSequenceSize _ <;> rfl
  | @explicit sep sites fields nonempty planned sliced =>
    have counts : fields.length = (retainSplitSites kind count sites).length + 1 := by
      simpa using bytes_length sliced
    simp only [checkedSplitFields, ite_eq_right allowed, explicitSplitSites, sites_eq planned,
      bytes_eq sliced, List.reverse_nil, List.nil_append, counts]
    cases checkSequenceSize _ with
    | error => rfl
    | ok => exact decode_fields fields

theorem contents_total (kind : StringSplit) (text : String) (count : Int) (sep : Option String)
    (admitted : sep ≠ some "") : ∃ contents, SplitContents kind text count sep contents := by
  cases sep with
  | none =>
    cases kind with
    | left =>
      obtain ⟨fields, ran⟩ := space_total text.toList (replacementBudget count) []
      exact ⟨_, .whitespaceLeft rfl ran⟩
    | right =>
      obtain ⟨fields, ran⟩ := space_total text.toList.reverse (replacementBudget count) []
      exact ⟨_, .whitespaceRight rfl ran⟩
  | some sep =>
    obtain ⟨sites, planned⟩ := sites_total text sep (if kind = .left then count else -1)
    obtain ⟨fields, sliced⟩ := bytes_total text.toUTF8 sep.toUTF8.size 0 (retainSplitSites kind count sites)
    obtain ⟨strings, encoded⟩ := text_fields (retained_valid planned) (by simp) sliced
    exact ⟨strings, .explicit (fun empty => admitted (congrArg some empty)) planned (encoded.symm ▸ sliced)⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
