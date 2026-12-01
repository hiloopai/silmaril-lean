module

import Silmaril.Formats.JsonDemo.Lexer.Thms

open Silmaril.Formats.JsonDemo

-- Space inside the string belongs to that lexeme. Byte offsets account for UTF-8 and escapes.
private def quotedWhitespace : List UInt8 :=
  [0x20, 0x09, 0x5B, 0x22, 0xC3, 0xA9, 0x20, 0x5C, 0x74, 0x22, 0x2C,
   0x20, 0x2D, 0x30, 0x45, 0x2B, 0x30, 0x30, 0x5D, 0x0D, 0x0A]

example : scan quotedWhitespace = .ok ⟨[
    .whitespace 0x20 0, .whitespace 0x09 1, .significant ⟨.arrayOpen, 2⟩,
    .significant ⟨.string "é \t", 3⟩, .significant ⟨.comma, 10⟩, .whitespace 0x20 11,
    .significant ⟨.number "-0E+00", 12⟩, .significant ⟨.arrayClose, 18⟩,
    .whitespace 0x0D 19, .whitespace 0x0A 20], 21⟩ := rfl

example : lex quotedWhitespace = .ok ⟨[⟨.arrayOpen, 2⟩, ⟨.string "é \t", 3⟩,
    ⟨.comma, 10⟩, ⟨.number "-0E+00", 12⟩, ⟨.arrayClose, 18⟩], 21⟩ :=
  (lex_eq_scan_filter _).trans rfl

example : lex [0x20, 0x09, 0x0D, 0x0A] = .ok ⟨[], 4⟩ :=
  (lex_eq_scan_filter _).trans rfl

-- ` [ truefalse` fails at the first byte after `true`.
example : lex [0x20, 0x5B, 0x20, 0x74, 0x72, 0x75, 0x65, 0x66, 0x61, 0x6C, 0x73, 0x65] =
    .error ⟨.invalidTokenBoundary, 7⟩ :=
  (lex_eq_scan_filter _).trans rfl

-- Whitespace cannot join the fragments of `nu ll` or escape a raw tab inside quotes.
example : lex [0x6E, 0x75, 0x20, 0x6C, 0x6C] = .error ⟨.invalidLiteral, 2⟩ :=
  (lex_eq_scan_filter _).trans rfl

example : lex [0x22, 0x61, 0x09, 0x22] = .error ⟨.unescapedControl, 2⟩ :=
  (lex_eq_scan_filter _).trans rfl

example : Internal.lexLoop 1 ⟨[0x20], 42⟩ [] = .error ⟨.fuelExhausted, 43⟩ :=
  (lexLoop_eq_scanLoop_filter 1 ⟨[0x20], 42⟩ []).trans rfl
