module

public import Silmaril.Formats.Grammar.C.Word.Defs
import Silmaril.Formats.Grammar.Alphabet.Prefix.Thms
import Silmaril.Formats.Grammar.C.Literal.Thms
import Silmaril.Formats.Grammar.C.Thms
import Silmaril.Formats.Grammar.Prefix.Thms
import Silmaril.Formats.Tokenization.Literal.Thms

public section

namespace Silmaril.Proofs.Formats.Grammar.C.Word

open Silmaril.Formats.Grammar
open Silmaril.Formats.Grammar.Alphabet (AsciiClass cIdentifierStart cIdentifierContinue)
open Silmaril.Formats.Grammar.C
open Silmaril.Formats.Grammar.C.Word
open Silmaril.Formats.Tokenization (Bytes)
open Silmaril.Formats.Tokenization.Literal (utf8Lookup Lookup domain_utf8Lookup)

theorem classify_keyword_iff (edition : Edition) (spelling : Bytes) :
    classify edition spelling = .keyword ↔ IsKeyword edition spelling := by
  have lookup : (utf8Lookup (keywordDictionary edition).lookup spelling).isSome ↔
      IsKeyword edition spelling := by
    change (utf8Lookup (keywordDictionary edition).lookup).domain spelling ↔ _
    rw [domain_utf8Lookup]
    exact exists_congr fun word =>
      and_congr (keywordDictionary_lookup_isSome_iff edition word) Iff.rfl
  unfold classify
  split <;> simp_all

theorem classify_identifier_iff (edition : Edition) (spelling : Bytes) :
    classify edition spelling = .identifier ↔ ¬ IsKeyword edition spelling := by
  rw [← classify_keyword_iff]
  cases classify edition spelling <;> simp

theorem parseSpelling_eq_some_iff {input spelling rest : Bytes} :
    parseSpelling input = some (spelling, rest) ↔
      input = spelling ++ rest ∧ IsSpelling spelling ∧ (cIdentifierContinue none true).Stops rest := by
  constructor
  · intro h
    unfold parseSpelling Prefix.bind at h
    cases hfirst : (cIdentifierStart none).byteParser input with
    | none => simp [hfirst] at h
    | some start =>
      obtain ⟨first, mid⟩ := start
      simp only [hfirst] at h
      rcases Option.map_eq_some_iff.mp h with ⟨⟨tail, suffix⟩, hmany, heq⟩
      cases heq
      obtain ⟨rfl, hstart⟩ := AsciiClass.byteParser_eq_some_iff.mp hfirst
      obtain ⟨rfl, htail, hstop⟩ := AsciiClass.manyBytes_eq_some_iff.mp hmany
      exact ⟨rfl, ⟨hstart, htail⟩, hstop⟩
  · rintro ⟨rfl, hword, hstop⟩
    cases spelling with
    | nil => exact hword.elim
    | cons first tail =>
      obtain ⟨hstart, htail⟩ := hword
      have hfirst : (cIdentifierStart none).byteParser ((first :: tail) ++ rest) =
          some (first, tail ++ rest) :=
        AsciiClass.byteParser_eq_some_iff.mpr ⟨rfl, hstart⟩
      have hmany : (cIdentifierContinue none true).manyBytes (tail ++ rest) = some (tail, rest) :=
        AsciiClass.manyBytes_eq_some_iff.mpr ⟨rfl, htail, hstop⟩
      simp only [parseSpelling, Prefix.bind, hfirst, hmany, Option.map_some]

theorem parse_models (edition : Edition) : Prefix.Models (parse edition) (Matches edition) := by
  intro input token rest
  constructor
  · intro h
    rcases Option.map_eq_some_iff.mp h with ⟨⟨spelling, suffix⟩, hword, heq⟩
    cases heq
    obtain ⟨hsplit, hspell, hstop⟩ := parseSpelling_eq_some_iff.mp hword
    exact ⟨hsplit, hspell, hstop, classify_keyword_iff edition spelling⟩
  · rintro ⟨hsplit, hspell, hstop, hkind⟩
    have hc : classify edition token.spelling = token.kind := by
      obtain ⟨spelling, kind⟩ := token
      cases kind with
      | keyword => exact (classify_keyword_iff edition spelling).mpr (hkind.mp rfl)
      | identifier => exact (classify_identifier_iff edition spelling).mpr (by simpa using hkind)
    exact Option.map_eq_some_iff.mpr ⟨(token.spelling, rest),
      parseSpelling_eq_some_iff.mpr ⟨hsplit, hspell, hstop⟩, by simp [hc]⟩

theorem observe_iff (edition : Edition) (input : Bytes) (result : Prefix.Observation Token) :
    observe edition input = some result ↔
      Matches edition input result.value result.rest ∧ result.stop = result.value.spelling.length := by
  refine (Prefix.observe_iff (parse_models edition) input result).trans ?_
  constructor
  · rintro ⟨hm, consumed, hsplit, hstop⟩
    have h : consumed = result.value.spelling :=
      (List.append_left_inj result.rest).mp (hsplit.symm.trans hm.1)
    exact ⟨hm, h ▸ hstop⟩
  · rintro ⟨hm, hstop⟩
    exact ⟨hm, result.value.spelling, hm.1, hstop⟩

theorem observe_c99_iff_c11 (input : Bytes) (result : Prefix.Observation Token)
    (h : IsKeyword .c11 result.value.spelling → IsKeyword .c99 result.value.spelling) :
    observe .c99 input = some result ↔ observe .c11 input = some result := by
  have same : IsKeyword .c11 result.value.spelling ↔ IsKeyword .c99 result.value.spelling :=
    ⟨h, fun ⟨word, hm, he⟩ => ⟨word, c99_keywords_subset_c11 hm, he⟩⟩
  simp only [observe_iff, Matches, same]

end Silmaril.Proofs.Formats.Grammar.C.Word

end
