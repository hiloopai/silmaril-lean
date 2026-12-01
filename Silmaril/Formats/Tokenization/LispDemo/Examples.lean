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

/-! ## ASCII bridge to the char tokenizer -/

/-- The ASCII bytes of `(a b)`. -/
example : asciiBytes "(a b)".toList = [40, 97, 32, 98, 41] := by decide

/-- Concrete encoding bridge: tokenize `(a b)`, map to byte tokens, encode — the ASCII bytes. -/
example : encodeList encode ((tokenize "(a b)".toList).map ofCharTok) = [40, 97, 32, 98, 41] := by
  rw [encodeList_tokenize]; decide

/-- Concrete consumption round-trip (an instance of `consumeList_tokenize`). -/
example : consumeList consume ((tokenize "(a b)".toList).map ofCharTok)
    (asciiBytes "(a b)".toList) = some [] :=
  consumeList_tokenize _

/-! ## ASCII faithfulness -/

example : byteOf '(' = 40 := by decide
example : Ascii '(' := by decide
/-- `byteOf` recovers the code point on the ASCII fragment. -/
example : (byteOf 'a').toNat = 'a'.toNat := byteOf_toNat (by decide)

end Silmaril.Formats.Tokenization.LispDemo
