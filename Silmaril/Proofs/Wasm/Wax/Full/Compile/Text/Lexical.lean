module

public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
public import Silmaril.Formats.SExp.EncodingWatDefs
import Silmaril.Formats.SExp.EncodingWatExec

public section

/-! # Proofs: rendered strings and identifiers are tokens of the formal WAT lexical grammar -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Lexical

open Silmaril.Wasm.Wax.Full.Escape
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

theorem hexDigit_spec : ∀ n, n < 16 → IsHexDigit (hexDigit n) ∧ hexVal (hexDigit n) = n := by
  decide

theorem elem_hexByte (x : UInt8) : StringElem (hexByte x) [x] := by
  have h1 : x.toNat / 16 < 16 := by have := x.toNat_lt; omega
  have h2 : x.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨d1, v1⟩ := hexDigit_spec _ h1
  obtain ⟨d2, v2⟩ := hexDigit_spec _ h2
  have e := StringElem.byte d1 d2
  rw [v1, v2] at e
  have : UInt8.ofNat (16 * (x.toNat / 16) + x.toNat % 16) = x := by
    rw [show 16 * (x.toNat / 16) + x.toNat % 16 = x.toNat by omega]; simp
  rw [this] at e
  exact e

theorem elem_escChar (c : Char) (h : needsHex c = false) :
    StringElem (escChar c) (String.utf8EncodeChar c) := by
  unfold escChar
  by_cases ht : c = '\t'
  · subst ht; exact (show String.utf8EncodeChar '\t' = [9] by decide) ▸ by simpa using StringElem.tab
  by_cases hn : c = '\n'
  · subst hn; exact (show String.utf8EncodeChar '\n' = [10] by decide) ▸ by simpa using StringElem.newline
  by_cases hr : c = '\r'
  · subst hr; exact (show String.utf8EncodeChar '\r' = [13] by decide) ▸ by simpa using StringElem.ret
  by_cases hq : c = '"'
  · subst hq; exact (show String.utf8EncodeChar '"' = [34] by decide) ▸ by simpa using StringElem.dquote
  by_cases hb : c = '\\'
  · subst hb; exact (show String.utf8EncodeChar '\\' = [92] by decide) ▸ by simpa using StringElem.backslash
  have hlo : ¬ c.toNat < 32 := by
    intro hlt; simp [needsHex, hlt, ht, hn, hr] at h
  have h127 : c.toNat ≠ 127 := by
    intro he; simp [needsHex, he] at h
  simp only [ht, hn, hr, hq, hb, ite_false]
  rw [← charUtf8_eq]
  exact StringElem.char (by omega) h127 hq hb

theorem body_hexBytes (l : List UInt8) : StringBody (l.flatMap hexByte) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact StringBody.cons (b := [x]) (elem_hexByte x) ih

theorem body_escChars (l : List Char) (h : l.any needsHex = false) :
    StringBody (l.flatMap escChar) (l.flatMap String.utf8EncodeChar) := by
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, List.flatMap_cons]
    exact StringBody.cons (elem_escChar c h.1) (ih h.2)

theorem body_escapeChars (b : ByteArray) : StringBody (escapeChars b) b.data.toList := by
  unfold escapeChars
  split
  · next cs hcs =>
    split
    · exact body_hexBytes _
    · next hany =>
      have hsome : b.utf8Decode?.isSome := by simp [hcs]
      have henc := ByteArray.utf8Encode_get_utf8Decode? (b := b) (h := hsome)
      simp only [hcs, Option.get_some] at henc
      have : cs.toList.flatMap String.utf8EncodeChar = b.data.toList := by rw [← henc]; rfl
      rw [← this]
      exact body_escChars _ (by simpa using hany)
  · exact body_hexBytes _

theorem stringLit_quoteBytes (b : ByteArray) (h : b.size < 2 ^ 32) :
    StringLit (quoteBytes b).toList b.data.toList := by
  refine ⟨escapeChars b, ?_, body_escapeChars b, by simpa using h⟩
  simp [quoteBytes]

theorem isIdChar_iff (c : Char) : isIdChar c = true ↔ IsIdChar c := by
  simp [isIdChar]

theorem nameLit_quote (x : String) (h : x.toUTF8.size < 2 ^ 32) :
    NameLit (quote x).toList x := by
  refine ⟨_, stringLit_quoteBytes _ h, ?_⟩
  have := Silmaril.Unicode.utf8?_utf8 x
  simpa [Silmaril.Unicode.utf8] using this

theorem runAtom3_idSpelling (x : String) (hne : x ≠ "") (h : x.toUTF8.size < 2 ^ 32) :
    RunAtom3 (idSpelling x).toList (.id x) := by
  unfold idSpelling
  split
  · next hv =>
    simp only [isValidIdentifier, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at hv
    have hl : ("$" ++ x).toList = '$' :: x.toList := by simp [String.toList_append]
    rw [hl]
    have := IdRun.id (rest := x.toList) hv.1 (fun c hc => (isIdChar_iff c).1 (hv.2 c hc))
    simpa using RunAtom3.idRun this
  · have hl : ("$" ++ quote x).toList = '$' :: (quote x).toList := by simp [String.toList_append]
    rw [hl]
    exact RunAtom3.quotedId (nameLit_quote x h) hne

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Text.Lexical
