module

import Silmaril.Formats.JsonDemo.Defs
meta import Silmaril.Formats.JsonDemo.Defs

open Silmaril.Formats.JsonDemo

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def accepts (input : String) (expected : Value) : Bool :=
  (parse (bytes input)).toOption == some expected

private def rejects (input : List UInt8) (expected : Error) : Bool :=
  match parse input with
  | .ok _ => false
  | .error error => error == expected

-- Closed examples checked by kernel reduction.
example : parse [0x6E, 0x75, 0x6C, 0x6C] = .ok .null := rfl
example : parse [0x22, 0xC2, 0xA2, 0x22] = .ok (.string "¢") := rfl
example : parse [0x5B, 0x5D, 0x7B, 0x7D] = .error (.syntax ⟨.trailingInput, 2⟩) := rfl

-- The lexer and grammar can be run independently.
#guard (lex (bytes " \t[ \"é\", -0E+00 ]\r\n")).toOption == some
  ⟨[⟨.arrayOpen, 2⟩, ⟨.string "é", 4⟩, ⟨.comma, 8⟩,
    ⟨.number "-0E+00", 10⟩, ⟨.arrayClose, 17⟩], 20⟩
#guard (parseTokens ⟨[⟨.arrayOpen, 5⟩, ⟨.bool true, 8⟩, ⟨.arrayClose, 13⟩], 15⟩).toOption ==
  some (.array [.bool true])

-- Complete texts and exact values.
#guard accepts " \t\r\nnull " .null
#guard accepts "true" (.bool true)
#guard accepts "false" (.bool false)
#guard accepts "\"\"" (.string "")
#guard accepts " \"scalar\" " (.string "scalar")
#guard accepts "-0" (.number "-0")
#guard accepts "1e-2" (.number "1e-2")
#guard accepts "123456789012345678901234567890.01200E+9999999999999999999999999999"
  (.number "123456789012345678901234567890.01200E+9999999999999999999999999999")
#guard accepts "{\"b\":[true, null, {}, [1,-0.25E+03]],\"a\":[]}"
  (.object [("b", .array [.bool true, .null, .object [],
    .array [.number "1", .number "-0.25E+03"]]), ("a", .array [])])
#guard accepts "{\"a\":0,\"\\u0061\":1,\"a\":2}"
  (.object [("a", .number "0"), ("a", .number "1"), ("a", .number "2")])

-- String escapes and UTF-8 boundaries (including the highest scalar).
#guard accepts "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\\u0000\""
  (.string (String.ofList ['"', '\\', '/', Char.ofNat 8, Char.ofNat 12, '\n', '\r', '\t', Char.ofNat 0]))
#guard accepts "\"é € 😀\"" (.string "é € 😀")
#guard accepts "\"\\u00e9 \\u20AC \\uD83d\\uDE00\"" (.string "é € 😀")
#guard accepts "\"\\uD800\\uDC00\\uDBFF\\uDFFF\""
  (.string (String.ofList [Char.ofNat 0x10000, Char.ofNat 0x10FFFF]))
#guard (parse [0x22, 0xC2, 0x80, 0xE0, 0xA0, 0x80, 0xF4, 0x8F, 0xBF, 0xBF, 0x22]).toOption ==
  some (.string (String.ofList [Char.ofNat 0x80, Char.ofNat 0x800, Char.ofNat 0x10FFFF]))
#guard (parse [0x22, 0xEF, 0xBB, 0xBF, 0x22]).toOption ==
  some (.string (String.ofList [Char.ofNat 0xFEFF]))

-- Exact lexical errors at the boundary, the offending byte, or EOF.
#guard rejects (bytes "nul") (.lex ⟨.invalidLiteral, 3⟩)
#guard rejects (bytes "falsE") (.lex ⟨.invalidLiteral, 4⟩)
#guard rejects (bytes "truefalse") (.lex ⟨.invalidTokenBoundary, 4⟩)
#guard rejects (bytes "1x") (.lex ⟨.invalidTokenBoundary, 1⟩)
#guard rejects (bytes "\"a\"\"b\"") (.lex ⟨.invalidTokenBoundary, 3⟩)
#guard rejects (bytes "0x10") (.lex ⟨.invalidTokenBoundary, 1⟩)
#guard rejects (bytes "-") (.lex ⟨.invalidNumber, 1⟩)
#guard rejects (bytes "01") (.lex ⟨.invalidNumber, 1⟩)
#guard rejects (bytes "-01") (.lex ⟨.invalidNumber, 2⟩)
#guard rejects (bytes "1.") (.lex ⟨.invalidNumber, 2⟩)
#guard rejects (bytes "1.e2") (.lex ⟨.invalidNumber, 2⟩)
#guard rejects (bytes "1e") (.lex ⟨.invalidNumber, 2⟩)
#guard rejects (bytes "1e+]") (.lex ⟨.invalidNumber, 3⟩)
#guard rejects (bytes "+1") (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects (bytes ".5") (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects (bytes "NaN") (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects (bytes "TRUE") (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects (bytes "null /* comment */") (.lex ⟨.unexpectedByte, 5⟩)
#guard rejects [0x0B] (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects [0xC2, 0xA0] (.lex ⟨.unexpectedByte, 0⟩)
#guard rejects [0xEF, 0xBB, 0xBF, 0x30] (.lex ⟨.unexpectedByte, 0⟩)

-- A malformed UTF-8 sequence inside a string is reported at its first byte.
#guard rejects [0x22, 0x80, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xC0, 0xAF, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xE0, 0x80, 0xAF, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xED, 0xA0, 0x80, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xF4, 0x90, 0x80, 0x80, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xC2, 0x22] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xF0, 0x90, 0x80] (.lex ⟨.invalidUtf8, 1⟩)
#guard rejects [0x22, 0xC2, 0xA2, 0x1F, 0x22] (.lex ⟨.unescapedControl, 3⟩)
#guard rejects (bytes "\"abc") (.lex ⟨.unterminatedString, 4⟩)
#guard rejects (bytes "\"\\") (.lex ⟨.invalidEscape, 2⟩)
#guard rejects (bytes "\"\\x20\"") (.lex ⟨.invalidEscape, 2⟩)
#guard rejects (bytes "\"\\u12X4\"") (.lex ⟨.invalidUnicodeEscape, 5⟩)
#guard rejects (bytes "\"\\u12") (.lex ⟨.invalidUnicodeEscape, 5⟩)
#guard rejects (bytes "\"\\uD800\"") (.lex ⟨.unpairedSurrogate, 1⟩)
#guard rejects (bytes "\"\\uDC00\\uD800\"") (.lex ⟨.unpairedSurrogate, 1⟩)
#guard rejects (bytes "\"\\uD800\\u0041\"") (.lex ⟨.unpairedSurrogate, 1⟩)
#guard rejects (bytes "\"\\uD800\\uD8ZZ\"") (.lex ⟨.invalidUnicodeEscape, 11⟩)

-- Grammar errors, including EOF after whitespace and trailing complete tokens.
#guard rejects (bytes "") (.syntax ⟨.expectedValue, 0⟩)
#guard rejects (bytes " \t\r\n") (.syntax ⟨.expectedValue, 4⟩)
#guard rejects (bytes "[1,]") (.syntax ⟨.expectedValue, 3⟩)
#guard rejects (bytes "[1 2]") (.syntax ⟨.expectedArraySeparator, 3⟩)
#guard rejects (bytes "[1  \r") (.syntax ⟨.expectedArraySeparator, 5⟩)
#guard rejects (bytes "{true:0}") (.syntax ⟨.expectedObjectKey, 1⟩)
#guard rejects (bytes "{\"a\":1,}") (.syntax ⟨.expectedObjectKey, 7⟩)
#guard rejects (bytes "{\"é\" 1}") (.syntax ⟨.expectedColon, 6⟩)
#guard rejects (bytes "{\"a\":}") (.syntax ⟨.expectedValue, 5⟩)
#guard rejects (bytes "{\"a\":1]") (.syntax ⟨.expectedObjectSeparator, 6⟩)
#guard rejects (bytes "true false") (.syntax ⟨.trailingInput, 5⟩)
#guard rejects (bytes "[]{}") (.syntax ⟨.trailingInput, 2⟩)
#guard rejects (bytes "] @") (.lex ⟨.unexpectedByte, 2⟩)

-- Exercise input-derived fuel with both wide and nested containers.
#guard accepts ("[" ++ String.intercalate "," (List.replicate 256 "0") ++ "]")
  (.array (List.replicate 256 (.number "0")))
#guard accepts (String.ofList (List.replicate 64 '[' ++ ['0'] ++ List.replicate 64 ']'))
  ((List.replicate 64 ()).foldl (fun value _ => .array [value]) (.number "0"))
