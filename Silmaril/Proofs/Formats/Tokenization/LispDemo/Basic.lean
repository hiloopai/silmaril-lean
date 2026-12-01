module

public import Silmaril.Formats.Tokenization.LispDemo.Defs

/-! # Proofs for the byte-family Lisp demo -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Tokenization.LispDemo

open Silmaril Silmaril.Formats.Tokenization Silmaril.Formats.Tokenization.LispDemo
open Silmaril.Formats.SimpleLispToken (Tok detokenize filterWhitespace)

/-- Each byte token's spelling is the char token's characters, cast one byte each. -/
theorem encode_ofCharTok (t : Tok) : encode (ofCharTok t) = t.chars.map lowByte := by
  cases t <;> rfl

/-- The byte spelling of the mapped char-token list is the low-byte cast of the characters the
char tokenizer reassembles. -/
theorem encodeList_ofCharTok (ts : List Tok) :
    encodeList encode (ts.map ofCharTok) = (detokenize ts).map lowByte := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      have hd : detokenize (t :: ts) = t.chars ++ detokenize ts := by
        simp [detokenize]
      simp only [List.map_cons, encodeList, List.flatMap_cons, encode_ofCharTok, hd,
        List.map_append]
      rw [← encodeList, ih]

/-- Byte-level whitespace filtering agrees with the char layer's `filterWhitespace`. -/
theorem filterWs_ofCharTok (ts : List Tok) :
    filterWs (ts.map ofCharTok) = (filterWhitespace ts).map ofCharTok := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      cases t <;>
        simp_all [filterWs, filterWhitespace, ofCharTok, Tok.isWhitespace]

/-- On `Latin1` the low byte recovers the character's code point. -/
theorem lowByte_toNat {c : Char} (h : Latin1 c) : (lowByte c).toNat = c.toNat := by
  simp [lowByte, Nat.mod_eq_of_lt h]

/-- On `Latin1` the low-byte cast is injective: the byte stream faithfully represents the
characters. This domain is maximal (`lowByte_not_injective_above`). -/
theorem lowByte_inj {c d : Char} (hc : Latin1 c) (hd : Latin1 d)
    (h : lowByte c = lowByte d) : c = d := by
  have hnat : c.toNat = d.toNat := by
    have := congrArg UInt8.toNat h
    rwa [lowByte_toNat hc, lowByte_toNat hd] at this
  exact Char.ext (UInt32.toNat_inj.mp hnat)

/-- `Latin1` is the maximal injectivity domain: distinct code points `65` and `321` already cast
to the same byte. -/
theorem lowByte_not_injective_above :
    lowByte (Char.ofNat 65) = lowByte (Char.ofNat 321) ∧ Char.ofNat 65 ≠ Char.ofNat 321 := by
  decide

end Silmaril.Proofs.Formats.Tokenization.LispDemo
