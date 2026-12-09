module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Abi
import all Silmaril.Languages.Rust.Grammar.ExternBlock.Abi

public section

namespace Silmaril.Proofs.Languages.Rust.Grammar

open Silmaril.Languages.Rust
open Silmaril.Languages.Rust.Grammar

private theorem decodeHexChar_iff {hi lo out : Char} :
    decodeHexChar hi lo = some out ↔ ExternAbiHexChar hi lo out := by
  simp [decodeHexChar, ExternAbiHexChar, Bool.and_eq_true, and_assoc]

private theorem decodeUnicodeChar_iff {digits : List Char} {out : Char} :
    decodeUnicodeChar digits = some out ↔ ExternAbiUnicodeChar digits out := by
  simp [decodeUnicodeChar, ExternAbiUnicodeChar, Bool.and_eq_true, and_assoc]

private theorem takeWhile_exact {p : Char → Bool} {xs ys : List Char} (all : xs.all p)
    (stop : ys.head?.any p = false) : (xs ++ ys).takeWhile p = xs := by
  cases ys with
  | nil => simpa [List.all_eq_true] using (List.takeWhile_append_of_pos (l₂ := []) (List.all_eq_true.mp all))
  | cons c rest =>
    simp [List.takeWhile_append_of_pos (List.all_eq_true.mp all), show ¬ p c from by simpa using stop]

private theorem dropWhileStop {p : Char → Bool} (xs : List Char) :
    (xs.dropWhile p).head?.any p = false := by
  cases h : (xs.dropWhile p).head? with
  | none => rfl
  | some c =>
    have notP := List.head?_dropWhile_not p xs
    simp [h] at notP
    simpa [h] using notP

private theorem decodeContinuation_complete {skipped written decoded : List Char}
    (spaces : skipped.all externAbiContinuationSpace)
    (stop : written.head?.any externAbiContinuationSpace = false)
    (tail : decodeOrdinaryPayload written = some decoded) :
    decodeOrdinaryPayload ((skipped ++ written).dropWhile externAbiContinuationSpace) = some decoded := by
  rw [List.dropWhile_append_of_pos (List.all_eq_true.mp spaces)]
  cases written with
  | nil => exact tail
  | cons c rest => simpa [List.dropWhile_cons_of_neg (show ¬ externAbiContinuationSpace c from by simpa using stop)]

private theorem decodeOrdinaryPayload_sound {written decoded : List Char}
    (h : decodeOrdinaryPayload written = some decoded) :
    ExternAbiOrdinaryPayload written decoded := by
  unfold decodeOrdinaryPayload at h
  split at h
  · cases h; exact .close
  · rename_i hi lo rest
    cases hex : decodeHexChar hi lo with
    | none => simp [hex, bind, Option.bind] at h
    | some c =>
      cases tail : decodeOrdinaryPayload rest with
      | none => simp [hex, tail, bind, Option.bind] at h
      | some body =>
        simp only [hex, tail, bind, Option.bind] at h
        cases h
        exact .hex (decodeHexChar_iff.mp hex) (decodeOrdinaryPayload_sound tail)
  · rename_i input
    split at h
    · rename_i rest splitAtBrace
      have shorter := (List.dropWhile_suffix (l := input) abiUnicodeChar).length_le
      have joined := List.takeWhile_append_dropWhile (p := abiUnicodeChar) (l := input)
      rw [splitAtBrace] at shorter joined
      cases hex : decodeUnicodeChar (input.takeWhile abiUnicodeChar) with
      | none => simp [hex, bind, Option.bind] at h
      | some c =>
        cases tail : decodeOrdinaryPayload rest with
        | none => simp [hex, tail, bind, Option.bind] at h
        | some body =>
          simp only [hex, tail, bind, Option.bind] at h
          cases h
          have body := decodeOrdinaryPayload_sound tail
          rw [← joined]
          exact .unicodeDigits (decodeUnicodeChar_iff.mp hex) body
    · contradiction
  · rename_i rest
    have shorter := (List.dropWhile_suffix (l := rest) externAbiContinuationSpace).length_le
    have body := decodeOrdinaryPayload_sound h
    rw [← List.takeWhile_append_dropWhile (p := externAbiContinuationSpace) (l := rest)]
    exact .continuation List.all_takeWhile (dropWhileStop rest) body
  · rename_i rest
    have shorter := (List.dropWhile_suffix (l := rest) externAbiContinuationSpace).length_le
    have body := decodeOrdinaryPayload_sound h
    rw [← List.takeWhile_append_dropWhile (p := externAbiContinuationSpace) (l := rest)]
    exact .continuationCrLf List.all_takeWhile (dropWhileStop rest) body
  · rename_i c rest _ _ _ _ _
    split at h
    · rename_i plain
      cases tail : decodeOrdinaryPayload rest with
      | none => simp [tail] at h
      | some body =>
        simp only [tail, Option.map] at h
        cases h
        exact .plain plain.1 plain.2.1 plain.2.2 (decodeOrdinaryPayload_sound tail)
    · contradiction
  · contradiction
termination_by written.length
decreasing_by all_goals (simp_wf <;> (try simp_all only [List.length_cons]) <;> omega)

private theorem decodeUnicodePayload_complete {digits written decoded : List Char} {out : Char}
    (digit : ExternAbiUnicodeChar digits out) (tail : decodeOrdinaryPayload written = some decoded) :
    decodeOrdinaryPayload ('\\' :: 'u' :: '{' :: (digits ++ '}' :: written)) = some (out :: decoded) := by
  have take := takeWhile_exact (p := abiUnicodeChar) (xs := digits) digit.2.1 (ys := '}' :: written) rfl
  have drop : (digits ++ '}' :: written).dropWhile abiUnicodeChar = '}' :: written := by
    rw [List.dropWhile_append_of_pos (List.all_eq_true.mp digit.2.1)]
    rfl
  rw [decodeOrdinaryPayload]
  split
  · rename_i rest eq
    have r : rest = written := by simpa [drop, eq] using congrArg List.tail (eq.symm.trans drop)
    subst rest
    simp [take, decodeUnicodeChar_iff.mpr digit, tail, bind, Option.bind]
  · rename_i notClose
    exact False.elim (notClose written drop)

private theorem decodeOrdinaryPayload_complete {written decoded : List Char}
    (h : ExternAbiOrdinaryPayload written decoded) :
    decodeOrdinaryPayload written = some decoded := by
  induction h with
  | close => simp [decodeOrdinaryPayload]
  | plain printable notQuote notEscape _ ih =>
    simp [decodeOrdinaryPayload, printable, notQuote, notEscape, ih]
  | hex digit _ ih =>
    simp [decodeOrdinaryPayload, decodeHexChar_iff.mpr digit, ih, bind, Option.bind]
  | @unicode hi lo out written decoded digit _ ih =>
    have extended : ExternAbiUnicodeChar [hi, lo] out := by
      obtain ⟨h, l, print, result⟩ := digit
      simpa [ExternAbiUnicodeChar, abiUnicodeChar, h, l] using And.intro print result
    exact decodeUnicodePayload_complete extended ih
  | unicodeDigits digit _ ih => exact decodeUnicodePayload_complete digit ih
  | continuation spaces stop _ ih =>
    simpa only [decodeOrdinaryPayload] using decodeContinuation_complete spaces stop ih
  | continuationCrLf spaces stop _ ih =>
    simpa only [decodeOrdinaryPayload] using decodeContinuation_complete spaces stop ih

private theorem decodeRawPayload_sound {hashes : Nat} {written decoded : List Char}
    (h : decodeRawPayload hashes written = some decoded) :
    ExternAbiRawPayload hashes written decoded := by
  unfold decodeRawPayload at h
  split at h
  · split at h
    · rename_i closing
      cases h
      rw [closing]
      exact .close
    · contradiction
  · rename_i c rest notQuote
    split at h
    · rename_i printable
      cases tail : decodeRawPayload hashes rest with
      | none => simp [tail] at h
      | some body =>
        simp only [tail, Option.map] at h
        cases h
        exact .plain printable notQuote (decodeRawPayload_sound tail)
    · contradiction
  · contradiction
termination_by written.length

private theorem decodeRawPayload_complete {hashes : Nat} {written decoded : List Char}
    (h : ExternAbiRawPayload hashes written decoded) :
    decodeRawPayload hashes written = some decoded := by
  induction h with
  | close => simp [decodeRawPayload]
  | plain printable _ _ ih => simp [decodeRawPayload, printable, ih]

private theorem decodeRawOpening_sound {hashes : Nat} {written decoded : List Char}
    (h : decodeRawOpening hashes written = some decoded) :
    ExternAbiRawOpening hashes written decoded := by
  unfold decodeRawOpening at h
  split at h
  · exact .hash (decodeRawOpening_sound h)
  · split at h
    · rename_i bounded
      exact .quote bounded (decodeRawPayload_sound h)
    · contradiction
  · contradiction
termination_by written.length

private theorem decodeRawOpening_complete {hashes : Nat} {written decoded : List Char}
    (h : ExternAbiRawOpening hashes written decoded) :
    decodeRawOpening hashes written = some decoded := by
  induction h with
  | hash _ ih => simpa [decodeRawOpening] using ih
  | quote bounded body => simp [decodeRawOpening, bounded, decodeRawPayload_complete body]

private theorem decodeAbiChars_iff {written : List Char} {decoded : String} :
    decodeAbiChars written = some decoded ↔ ExternAbiDecoded written decoded := by
  constructor
  · intro h
    unfold decodeAbiChars at h
    split at h
    · rename_i rest
      cases parsed : decodeOrdinaryPayload rest with
      | none => simp [parsed] at h
      | some body =>
        simp only [parsed, Option.map] at h
        cases h
        exact .ordinary (decodeOrdinaryPayload_sound parsed)
    · rename_i rest
      cases parsed : decodeRawOpening 0 rest with
      | none => simp [parsed] at h
      | some body =>
        simp only [parsed, Option.map] at h
        cases h
        exact .raw (decodeRawOpening_sound parsed)
    · contradiction
  · intro h
    cases h with
    | ordinary body => simp [decodeAbiChars, decodeOrdinaryPayload_complete body]
    | raw opening => simp [decodeAbiChars, decodeRawOpening_complete opening]

theorem decodeExternAbiSpelling_iff {spelling decoded : String} :
    decodeExternAbiSpelling spelling = some decoded ↔ ExternAbiDecoded spelling.toList decoded :=
  decodeAbiChars_iff

theorem supportsForeignVariadicAbi_iff {abi : Option ExternAbi} :
    supportsForeignVariadicAbi abi = true ↔ ExternAbiVariadic abi := by
  cases abi with
  | none => simp [supportsForeignVariadicAbi, ExternAbiVariadic]
  | some abi =>
    simp only [supportsForeignVariadicAbi, ExternAbiVariadic, ← decodeExternAbiSpelling_iff]
    cases decodeExternAbiSpelling abi.spelling <;> simp [Option.any]

end Silmaril.Proofs.Languages.Rust.Grammar
