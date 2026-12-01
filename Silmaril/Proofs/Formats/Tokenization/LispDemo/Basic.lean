module

public import Silmaril.Formats.Tokenization.LispDemo.Defs

/-! # Proofs for the byte-family Lisp demo -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Tokenization.LispDemo

open Silmaril Silmaril.Formats.Tokenization Silmaril.Formats.Tokenization.LispDemo
open Silmaril.Formats.SimpleLispToken (Tok detokenize filterWhitespace)

/-- Each byte token's spelling is the char token's characters, encoded one byte each. -/
theorem encode_ofCharTok (t : Tok) : encode (ofCharTok t) = t.chars.map byteOf := by
  cases t <;> rfl

/-- The byte spelling of the mapped char-token list is the ASCII encoding of the characters the
char tokenizer reassembles. -/
theorem encodeList_ofCharTok (ts : List Tok) :
    encodeList encode (ts.map ofCharTok) = (detokenize ts).map byteOf := by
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

/-- On the ASCII fragment the byte recovers the character's code point. -/
theorem byteOf_toNat {c : Char} (h : Ascii c) : (byteOf c).toNat = c.toNat := by
  have h256 : c.toNat < 256 := by have : c.toNat < 128 := h; omega
  simp [byteOf, Nat.mod_eq_of_lt h256]

/-- On the ASCII fragment `byteOf` is injective: the byte stream faithfully represents the
characters. -/
theorem byteOf_injOn_ascii {c d : Char} (hc : Ascii c) (hd : Ascii d)
    (h : byteOf c = byteOf d) : c = d := by
  have hnat : c.toNat = d.toNat := by
    have := congrArg UInt8.toNat h
    rwa [byteOf_toNat hc, byteOf_toNat hd] at this
  exact Char.ext (UInt32.toNat_inj.mp hnat)

end Silmaril.Proofs.Formats.Tokenization.LispDemo
