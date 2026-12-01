module

public import Silmaril.Formats.Tokenization.LispDemo.Thms

/-! # The byte-family Lisp demo: examples

Byte-level `encode`/`consume`/`filterWs` are structural and evaluate in the
kernel (`decide`). Facts that mention the well-founded char tokenizer are checked
as instances of the bridge theorems, or by rewriting with them and then
evaluating the (structural) ASCII encoding. -/

namespace Silmaril.Formats.Tokenization.LispDemo

open Silmaril Silmaril.Formats.Tokenization
open Silmaril.Formats.SimpleLispToken (tokenize)

/-! ## Byte-level encoding and consumption -/

example : encode .lparen = [40] := by decide
example : encode (.atom [97]) = [97] := by decide

/-- `(a b)` as byte tokens encodes to its ASCII bytes. -/
example : encodeList encode [.lparen, .atom [97], .ws [32], .atom [98], .rparen]
    = [40, 97, 32, 98, 41] := by decide

/-- The induced consumer reads exactly those tokens off the byte stream. -/
example : consumeList consume [.lparen, .atom [97], .ws [32], .atom [98], .rparen]
    [40, 97, 32, 98, 41] = some [] := by decide

/-- A wrong token order fails to consume. -/
example : consumeList consume [.rparen, .atom [97]] [40, 97] = none := by decide

/-! ## Preserving vs filtered -/

example : filterWs [.lparen, .atom [97], .ws [32], .atom [98], .rparen]
    = [.lparen, .atom [97], .atom [98], .rparen] := by decide

/-! ## Bridge to the char tokenizer -/

/-- The low-byte cast of `(a b)`. -/
example : lowBytes "(a b)".toList = [40, 97, 32, 98, 41] := by decide

/-- Concrete encoding bridge: tokenize `(a b)`, map to byte tokens, encode — the low-byte cast. -/
example : encodeList encode ((tokenize "(a b)".toList).map ofCharTok) = [40, 97, 32, 98, 41] := by
  rw [encodeList_tokenize]; decide

/-- Concrete consumption round-trip (an instance of `consumeList_tokenize`). -/
example : consumeList consume ((tokenize "(a b)".toList).map ofCharTok)
    (lowBytes "(a b)".toList) = some [] :=
  consumeList_tokenize _

/-! ## Faithfulness and its exact (Latin-1) domain -/

example : lowByte '(' = 40 := by decide
/-- `lowByte` recovers the code point throughout `Latin1`, ASCII and beyond. -/
example : (lowByte 'a').toNat = 'a'.toNat := lowByte_toNat (by decide)
example : (lowByte (Char.ofNat 200)).toNat = 200 := lowByte_toNat (by decide)
/-- Injectivity is maximal at `Latin1`: codepoints `65` and `321` collide beyond it. -/
example : lowByte (Char.ofNat 65) = lowByte (Char.ofNat 321) ∧ Char.ofNat 65 ≠ Char.ofNat 321 :=
  lowByte_not_injective_above
/-- ASCII is a strict sub-fragment of the injectivity domain `Latin1`. -/
example : Ascii '(' := by decide
example : Latin1 (Char.ofNat 200) := by decide

end Silmaril.Formats.Tokenization.LispDemo
