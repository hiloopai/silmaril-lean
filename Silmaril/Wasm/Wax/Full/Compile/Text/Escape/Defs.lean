module

public import Silmaril.Formats.SExp.EncodingWatDefs

@[expose] public section

/-! # Wax full lowering: WAT strings and identifiers

The spelling of WAT string literals and `$id`s used by the text renderer, transcribed
from [ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`):

* `escapeChars` is `Wax_utils.Unicode.escape_string` (`src/lib-utils/unicode.ml`). A
  byte string that is valid UTF-8 and has no control character other than tab, line
  feed and carriage return is kept readable: only `"`, `\`, tab, line feed and carriage
  return are escaped. Any other byte string (binary data, or text with a control
  character) is written entirely as `\hh` escapes, lower-case.
* `isIdChar` and `isValidIdentifier` are `Lexer.is_valid_identifier`
  (`src/lib-wasm/lexer.ml`); `idSpelling` is `Output.id_string` (`src/lib-wasm/output.ml`):
  `$x` when `x` is a non-empty run of `idchar`s, the quoted form `$"…"` otherwise.

`readStringBody` and `readId` read these spellings back. They are the checkers for the
renderer's image, stated against this file's own grammar: they accept `\t \n \r \" \' \\`
and `\hh`, but not the `\u{…}` escape, which the renderer never writes. `Thms` proves
that they invert `escapeChars` and `idSpelling`, including where the token ends. They
are not a WAT lexer, and no statement here concerns another reader.
-/

namespace Silmaril.Wasm.Wax.Full.Escape

/-- WAT `idchar`: ASCII letters and digits and the listed punctuation. This is the
formal lexical grammar's `Tidchar` (`Formats.SExpEncoding.Wat.IsIdChar`), decided. -/
def isIdChar (c : Char) : Bool := decide (Silmaril.Formats.SExpEncoding.Wat.IsIdChar c)

/-- `Lexer.is_valid_identifier`: a non-empty run of `idchar`s. -/
def isValidIdentifier (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.all isIdChar

/-- `Unicode.has_hex_escape`, on a decoded character: a control character other than
tab, line feed and carriage return, or DEL. -/
def needsHex (c : Char) : Bool :=
  (c.toNat < 32 && c != '\t' && c != '\n' && c != '\r') || c.toNat == 127

/-- A lower-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- `\hh`: one byte as a hexadecimal escape. -/
def hexByte (b : UInt8) : List Char :=
  ['\\', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]

/-- The readable escape of one character. -/
def escChar (c : Char) : List Char :=
  if c = '\t' then ['\\', 't']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else [c]

/-- `Unicode.escape_string`: the body of a string literal for a byte string. -/
def escapeChars (b : ByteArray) : List Char :=
  match b.utf8Decode? with
  | some cs =>
    if cs.toList.any needsHex then b.data.toList.flatMap hexByte
    else cs.toList.flatMap escChar
  | none => b.data.toList.flatMap hexByte

/-- A string literal, quotes included, for a byte string. -/
def quoteBytes (b : ByteArray) : String := String.ofList ('"' :: escapeChars b ++ ['"'])

/-- A string literal for the UTF-8 encoding of a string. -/
def quote (s : String) : String := quoteBytes s.toUTF8

/-- `Output.id_string`: the spelling of a symbolic identifier. -/
def idSpelling (x : String) : String :=
  if isValidIdentifier x then "$" ++ x else "$" ++ quote x

/-! ## Reading the spellings back -/

/-- The value of a hexadecimal digit (either case). -/
def hexVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Prefix a byte run to a successful read. -/
def consBytes (bs : List UInt8) : Option (List UInt8 × List Char) → Option (List UInt8 × List Char)
  | some (out, rest) => some (bs ++ out, rest)
  | none => none

/-- The bytes of a string body up to its closing quote, and the characters after the
quote. A raw control character or DEL is rejected, as in WAT. -/
def readStringBody : List Char → Option (List UInt8 × List Char)
  | [] => none
  | c :: r =>
    if c = '"' then some ([], r)
    else if c = '\\' then
      match r with
      | [] => none
      | e :: r' =>
        if e = 't' then consBytes [9] (readStringBody r')
        else if e = 'n' then consBytes [10] (readStringBody r')
        else if e = 'r' then consBytes [13] (readStringBody r')
        else if e = '"' then consBytes [34] (readStringBody r')
        else if e = '\'' then consBytes [39] (readStringBody r')
        else if e = '\\' then consBytes [92] (readStringBody r')
        else match hexVal? e, r' with
          | some hi, l :: r'' =>
            match hexVal? l with
            | some lo => consBytes [(hi * 16 + lo).toUInt8] (readStringBody r'')
            | none => none
          | _, _ => none
    else if c.toNat < 32 || c.toNat == 127 then none
    else consBytes (String.utf8EncodeChar c) (readStringBody r)

/-- A `$id` token and the characters after it. -/
def readId : List Char → Option (String × List Char)
  | '$' :: r =>
    if r.head? = some '"' then do
      let (bs, rest) ← readStringBody r.tail
      let s ← String.fromUTF8? ⟨bs.toArray⟩
      pure (s, rest)
    else
      let cs := r.takeWhile isIdChar
      if cs.isEmpty then none else some (String.ofList cs, r.dropWhile isIdChar)
  | _ => none

end Silmaril.Wasm.Wax.Full.Escape
