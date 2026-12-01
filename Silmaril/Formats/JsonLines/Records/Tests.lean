module

import Silmaril.Formats.JsonLines.Records.Thms
meta import Silmaril.Formats.JsonLines.Records.Defs

namespace Silmaril.Formats.JsonLines.Records

open Silmaril.Formats.JsonDemo (Value)

/-- A document of raw bytes. Leaves are always well-formed. -/
private def doc (bytes : List UInt8) : KLBytes :=
  KLBytes.ofBytes (.leaf bytes.length (KBytes.leVal bytes)) rfl

-- Byte names: `0A` LF, `0D` CR, `31` `1`, `32` `2`, `5B` `[`, `5D` `]`, `2C` `,`, `7B` `{`,
-- `7D` `}`, `22` `"`, `61` `a`, `3A` `:`.

/-! ## Framing: empty input, final separator, no phantom record -/

example : parse .strict KLBytes.empty = .ok [] := rfl
example : parse .ndjson KLBytes.empty = .ok [] := rfl
example : parse .compatible KLBytes.empty = .ok [] := rfl

-- `1 LF`: one record. The empty line after the final LF is EOF, not a record.
example : parse .strict (doc [0x31, 0x0A]) = .ok [⟨0, 0, .number "1"⟩] := rfl
example : parse .ndjson (doc [0x31, 0x0A]) = .ok [⟨0, 0, .number "1"⟩] := rfl

-- `1`: the final LF is optional in JSON Lines and required in NDJSON (error at EOF).
example : parse .strict (doc [0x31]) = .ok [⟨0, 0, .number "1"⟩] := rfl
example : parse .ndjson (doc [0x31]) = .error ⟨.missingFinalNewline, 0, 0, 1⟩ := rfl

/-! ## CRLF, with the document split across two leaves -/

-- `{"a":1} CR LF` ++ `[true] CR LF`: line 1 starts at 9 (the CR is JSON whitespace).
private def crlf : KLBytes :=
  doc [0x7B, 0x22, 0x61, 0x22, 0x3A, 0x31, 0x7D, 0x0D, 0x0A] ++
    doc [0x5B, 0x74, 0x72, 0x75, 0x65, 0x5D, 0x0D, 0x0A]

example : parse .ndjson crlf =
    .ok [⟨0, 0, .object [("a", .number "1")]⟩, ⟨1, 9, .array [.bool true]⟩] := rfl

-- The one-pass walk agrees with `KLBytes.lineStart?` on every line.
example : (lines crlf).map (fun l => (l.index, l.start, l.terminated)) =
    [(0, 0, true), (1, 9, true), (2, 17, false)] ∧
    [0, 1, 2, 3].map crlf.lineStart? = [some 0, some 9, some 17, none] := by
  decide +kernel

/-! ## Errors in a later record: line, absolute offset, relative error -/

-- `1 CR LF 2 CR LF [1,] CR LF`: `]` is at relative offset 3 of line 2, which starts at 6.
example : parse .strict (doc [0x31, 0x0D, 0x0A, 0x32, 0x0D, 0x0A, 0x5B, 0x31, 0x2C, 0x5D, 0x0D,
    0x0A]) = .error ⟨.json (.syntax ⟨.expectedValue, 3⟩), 2, 6, 9⟩ := rfl

-- `1 LF {"a" CR LF`: a syntax error at the record's EOF, the boundary before the LF.
example : parse .strict (doc [0x31, 0x0A, 0x7B, 0x22, 0x61, 0x22, 0x0D, 0x0A]) =
    .error ⟨.json (.syntax ⟨.expectedColon, 5⟩), 1, 2, 7⟩ := rfl

-- `1 LF " FF " LF`: a lexical error (invalid UTF-8) at relative 1, absolute 3.
example : parse .strict (doc [0x31, 0x0A, 0x22, 0xFF, 0x22, 0x0A]) =
    .error ⟨.json (.lex ⟨.invalidUtf8, 1⟩), 1, 2, 3⟩ := rfl

-- A byte-order mark is not JSON syntax.
example : parse .strict (doc [0xEF, 0xBB, 0xBF, 0x31]) =
    .error ⟨.json (.lex ⟨.unexpectedByte, 0⟩), 0, 0, 0⟩ := rfl

/-! ## Blank lines, whitespace-only lines and lone CR -/

-- `1 LF LF 2 LF`: rejected by default, skipped by the compatible reader.
example : parse .strict (doc [0x31, 0x0A, 0x0A, 0x32, 0x0A]) =
    .error ⟨.blankLine, 1, 2, 2⟩ := rfl
example : parse .compatible (doc [0x31, 0x0A, 0x0A, 0x32, 0x0A]) =
    .ok [⟨0, 0, .number "1"⟩, ⟨2, 3, .number "2"⟩] := rfl

-- `1 CR LF CR LF 2`: a CRLF blank line is blank too.
example : parse .ndjson (doc [0x31, 0x0D, 0x0A, 0x0D, 0x0A, 0x32]) =
    .error ⟨.blankLine, 1, 3, 3⟩ := rfl
example : parse .compatible (doc [0x31, 0x0D, 0x0A, 0x0D, 0x0A, 0x32]) =
    .ok [⟨0, 0, .number "1"⟩, ⟨2, 5, .number "2"⟩] := rfl

-- `LF`: one blank line, not the empty document.
example : parse .strict (doc [0x0A]) = .error ⟨.blankLine, 0, 0, 0⟩ := rfl

-- `SP LF` is whitespace, not blank, even for the compatible reader.
example : parse .compatible (doc [0x20, 0x0A]) =
    .error ⟨.json (.syntax ⟨.expectedValue, 1⟩), 0, 0, 1⟩ := rfl

-- `1 CR 2 LF`: a lone CR does not end a line; it is whitespace inside the record.
example : parse .strict (doc [0x31, 0x0D, 0x32, 0x0A]) =
    .error ⟨.json (.syntax ⟨.trailingInput, 2⟩), 0, 0, 2⟩ := rfl

-- Non-ASCII UTF-8 inside a string (`"é"` = `22 C3 A9 22`) on line 1.
example : parseValues .strict (doc [0x31, 0x0A, 0x22, 0xC3, 0xA9, 0x22]) =
    .ok [.number "1", .string "é"] := rfl

end Silmaril.Formats.JsonLines.Records
