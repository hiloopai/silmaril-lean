module

public import Silmaril.Formats.Sqlite.JsonPath.Defs

/-! # SQLite JSON path parser, renderer, and observed lazy lookup

Pinned to SQLite 3.54.1 (`src/json.c`: `jsonLookupStep`, `jsonUnescapeOneChar`).

This module separates:
1. **Declared grammar (`parsePath`)**: upfront full-string validation starting at `$`,
   supporting bare labels `.label`, quoted labels `."..."` (with SQLite JSON/JSON5
   escapes), nonnegative array indices `[N]`, append `[#]`, and end-relative
   indices `[#-N]` (including `[#-0]`).
2. **Canonical rendering (`renderPath`)**: formats a `Path` back into SQLite path
   syntax.
3. **Observed SQLite 3.54.1 lazy/interleaved lookup (`resolveTextLazyBy` /
   `resolveTextLazy`)**: models `jsonLookupStep`'s quirk of checking `JSONB_ARRAY`
   before parsing `[...]` and returning `none` on any miss without validating the
   remaining path tail.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.JsonPath.Parse

open Silmaril.Formats Silmaril.Formats.Sqlite.JsonPath

universe u v

/-! ## Character helpers -/

/-- True iff `c` is an ASCII decimal digit `'0'..'9'`. -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Value of an ASCII hexadecimal digit, if valid. -/
def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- True iff `name` can be written as a bare (unquoted) SQLite dot label. -/
def validBareLabel (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: _ =>
    c != '"' && !(name.contains '.') && !(name.contains '[') && !(name.contains '\x00')

/-! ## Sub-parsers -/

/-- Consume characters of a bare label up to `.`, `[`, `\x00`, or end of input. -/
def takeBareLabel (pos : Nat) : List Char → List Char × Nat × List Char
  | [] => ([], pos, [])
  | c :: rest =>
    if c == '.' || c == '[' || c == '\x00' then
      ([], pos, c :: rest)
    else
      let (acc, pos', tail) := takeBareLabel (pos + 1) rest
      (c :: acc, pos', tail)

/-- Parse a 4-hex-digit `\uXXXX` code unit value. -/
def parseHex4 : List Char → Option (Nat × List Char)
  | h1 :: h2 :: h3 :: h4 :: rest =>
    match hexDigitVal? h1, hexDigitVal? h2, hexDigitVal? h3, hexDigitVal? h4 with
    | some d1, some d2, some d3, some d4 =>
      some (d1 * 4096 + d2 * 256 + d3 * 16 + d4, rest)
    | _, _, _, _ => none
  | _ => none

/-- Parse a 2-hex-digit `\xXX` byte value. -/
def parseHex2 : List Char → Option (Nat × List Char)
  | h1 :: h2 :: rest =>
    match hexDigitVal? h1, hexDigitVal? h2 with
    | some d1, some d2 => some (d1 * 16 + d2, rest)
    | _, _ => none
  | _ => none

/-- Decode one backslash escape inside a SQLite quoted member label, following
`jsonUnescapeOneChar` in SQLite 3.54.1 (`src/json.c`).
Input `cs` starts immediately after `'\\'`. -/
def parseQuotedEscape (pos : Nat) : List Char → Except PathError (Char × Nat × List Char)
  | [] => .error (.unterminatedQuote pos)
  | c :: rest =>
    if c == '"' then .ok ('"', pos + 1, rest)
    else if c == '\\' then .ok ('\\', pos + 1, rest)
    else if c == '/' then .ok ('/', pos + 1, rest)
    else if c == '\'' then .ok ('\'', pos + 1, rest)
    else if c == 'b' then .ok ('\x08', pos + 1, rest)
    else if c == 'f' then .ok ('\x0c', pos + 1, rest)
    else if c == 'n' then .ok ('\n', pos + 1, rest)
    else if c == 'r' then .ok ('\r', pos + 1, rest)
    else if c == 't' then .ok ('\t', pos + 1, rest)
    else if c == 'v' then .ok ('\x0b', pos + 1, rest)
    else if c == '0' then
      -- SQLite 3.54.1 JSON5 rule: `\0` must not be followed by an ASCII digit.
      match rest with
      | d :: _ =>
        if isAsciiDigit d then .error (.invalidEscape pos)
        else .ok ('\x00', pos + 1, rest)
      | [] => .ok ('\x00', pos + 1, [])
    else if c == 'x' then
      match parseHex2 rest with
      | some (v, tail) => .ok (Char.ofNat v, pos + 3, tail)
      | none => .error (.invalidEscape pos)
    else if c == 'u' then
      match parseHex4 rest with
      | none => .error (.invalidEscape pos)
      | some (v, tail) =>
        if 0xD800 ≤ v && v ≤ 0xDBFF then
          match tail with
          | b :: u :: tail2 =>
            if b == '\\' && u == 'u' then
              match parseHex4 tail2 with
              | some (vlo, tail3) =>
                if 0xDC00 ≤ vlo && vlo ≤ 0xDFFF then
                  let cp := ((v - 0xD800) * 1024) + (vlo - 0xDC00) + 0x10000
                  .ok (Char.ofNat cp, pos + 11, tail3)
                else
                  .error (.invalidEscape pos)
              | none => .error (.invalidEscape pos)
            else
              .error (.invalidEscape pos)
          | _ => .error (.invalidEscape pos)
        else if 0xDC00 ≤ v && v ≤ 0xDFFF then
          .error (.invalidEscape pos)
        else
          .ok (Char.ofNat v, pos + 5, tail)
    else
      .error (.invalidEscape pos)

/-- Parse the body of a quoted member label after the opening `'"'`. -/
def parseQuotedBodyAux : Nat → Nat → List Char →
    Except PathError (List Char × Nat × List Char)
  | 0, pos, _ => .error (.unterminatedQuote pos)
  | fuel + 1, pos, cs =>
    match cs with
    | [] => .error (.unterminatedQuote pos)
    | c :: rest =>
      if c == '\x00' then .error (.nulInPath pos)
      else if c == '"' then .ok ([], pos + 1, rest)
      else if c == '\\' then
        match parseQuotedEscape (pos + 1) rest with
        | .error e => .error e
        | .ok (ch, pos', tail) =>
          match parseQuotedBodyAux fuel pos' tail with
          | .error e => .error e
          | .ok (chs, pos'', tail') => .ok (ch :: chs, pos'', tail')
      else
        match parseQuotedBodyAux fuel (pos + 1) rest with
        | .error e => .error e
        | .ok (chs, pos', tail) => .ok (c :: chs, pos', tail)

/-- Parse the body of a quoted member label after the opening `'"'`. -/
def parseQuotedBody (pos : Nat) (cs : List Char) :
    Except PathError (List Char × Nat × List Char) :=
  parseQuotedBodyAux (cs.length + 1) pos cs

/-- Parse one `.` step starting immediately after `'.'`. -/
def parseDotStep (pos : Nat) : List Char → Except PathError (Step × Nat × List Char)
  | [] => .error (.emptyBareLabel pos)
  | c :: rest =>
    if c == '\x00' then .error (.nulInPath pos)
    else if c == '"' then
      match parseQuotedBody (pos + 1) rest with
      | .error e => .error e
      | .ok (chs, pos', tail) => .ok (.quotedLabel (String.ofList chs), pos', tail)
    else if c == '.' || c == '[' then
      .error (.emptyBareLabel pos)
    else
      let (acc, pos', tail) := takeBareLabel (pos + 1) rest
      .ok (.bareLabel (String.ofList (c :: acc)), pos', tail)

/-- Consume one or more ASCII decimal digits into a `Nat`. -/
def parseDigitsAux (pos acc : Nat) : List Char → Nat × Nat × List Char
  | [] => (acc, pos, [])
  | c :: rest =>
    if isAsciiDigit c then
      parseDigitsAux (pos + 1) (acc * 10 + (c.toNat - '0'.toNat)) rest
    else
      (acc, pos, c :: rest)

/-- Parse one `[` step starting immediately after `'['`. -/
def parseBracketStep (pos : Nat) : List Char → Except PathError (Step × Nat × List Char)
  | [] => .error (.unterminatedBracket pos)
  | c :: rest =>
    if c == '\x00' then .error (.nulInPath pos)
    else if c == '#' then
      match rest with
      | r :: after =>
        if r == ']' then .ok (.append, pos + 2, after)
        else if r == '-' then
          match after with
          | d :: after2 =>
            if isAsciiDigit d then
              let (n, pos', tail) := parseDigitsAux (pos + 3) (d.toNat - '0'.toNat) after2
              match tail with
              | close :: after3 =>
                if close == ']' then .ok (.fromEnd n, pos' + 1, after3)
                else if close == '\x00' then .error (.nulInPath pos')
                else .error (.invalidArrayIndex pos')
              | [] => .error (.unterminatedBracket pos')
            else
              .error (.invalidArrayIndex (pos + 2))
          | [] => .error (.unterminatedBracket (pos + 2))
        else
          .error (.invalidArrayIndex (pos + 1))
      | [] => .error (.unterminatedBracket (pos + 1))
    else if isAsciiDigit c then
      let (n, pos', tail) := parseDigitsAux (pos + 1) (c.toNat - '0'.toNat) rest
      match tail with
      | close :: after =>
        if close == ']' then .ok (.index n, pos' + 1, after)
        else if close == '\x00' then .error (.nulInPath pos')
        else .error (.invalidArrayIndex pos')
      | [] => .error (.unterminatedBracket pos')
    else
      .error (.invalidArrayIndex pos)

/-! ## Declared strict path parser -/

/-- Parse zero or more path steps after the leading `$` with structural step fuel. -/
def parseStepsAux : Nat → Nat → List Char → Except PathError Path
  | 0, pos, _ => .error (.unexpectedChar pos '\x00')
  | fuel + 1, pos, cs =>
    match cs with
    | [] => .ok []
    | c :: rest =>
      if c == '\x00' then .error (.nulInPath pos)
      else if c == '.' then
        match parseDotStep (pos + 1) rest with
        | .error e => .error e
        | .ok (step, pos', tail) =>
          match parseStepsAux fuel pos' tail with
          | .error e => .error e
          | .ok steps => .ok (step :: steps)
      else if c == '[' then
        match parseBracketStep (pos + 1) rest with
        | .error e => .error e
        | .ok (step, pos', tail) =>
          match parseStepsAux fuel pos' tail with
          | .error e => .error e
          | .ok steps => .ok (step :: steps)
      else
        .error (.unexpectedChar pos c)

/-- Parse a full SQLite JSON path string according to the declared grammar.
Requires a leading `$` and full input consumption. -/
def parsePath (text : String) : Except PathError Path :=
  match text.toList with
  | c :: rest =>
    if c == '$' then parseStepsAux (rest.length + 1) 1 rest
    else .error .missingRoot
  | [] => .error .missingRoot

/-! ## Canonical path renderer -/

/-- Escape one character inside a SQLite quoted member label. -/
def escapeQuotedChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c == '\x08' then "\\b"
  else if c == '\x0c' then "\\f"
  else if c == '\n' then "\\n"
  else if c == '\r' then "\\r"
  else if c == '\t' then "\\t"
  else if c == '\x0b' then "\\v"
  else String.singleton c

/-- Concatenate a list of strings (exposed for kernel reduction). -/
def concatStrings : List String → String
  | [] => ""
  | s :: ss => s ++ concatStrings ss

/-- Decimal digit character for `d < 10`. -/
def digitChar (d : Nat) : Char :=
  Char.ofNat ('0'.toNat + d)

/-- Render a natural number in base 10 (exposed for kernel reduction). -/
def natToDecimalAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := digitChar (n % 10)
    if n < 10 then d :: acc
    else natToDecimalAux fuel (n / 10) (d :: acc)

/-- Render a natural number in base 10. -/
def natToDecimal (n : Nat) : String :=
  String.ofList (natToDecimalAux (n + 1) n [])

/-- Escape a member name for `."..."` syntax. -/
def escapeQuotedLabel (name : String) : String :=
  concatStrings (name.toList.map escapeQuotedChar)

/-- Render one SQLite path step. If a `bareLabel` does not satisfy `validBareLabel`,
it is rendered in quoted form so the output remains syntactically valid. -/
def renderStep : Step → String
  | .bareLabel name =>
    if validBareLabel name then "." ++ name
    else ".\"" ++ escapeQuotedLabel name ++ "\""
  | .quotedLabel name => ".\"" ++ escapeQuotedLabel name ++ "\""
  | .index i => "[" ++ natToDecimal i ++ "]"
  | .fromEnd n => "[#-" ++ natToDecimal n ++ "]"
  | .append => "[#]"

/-- Render a full SQLite JSON path starting with `$`. -/
def renderPath (path : Path) : String :=
  "$" ++ concatStrings (path.map renderStep)

/-! ## Observed SQLite 3.54.1 interleaved (lazy) lookup -/

section LazyLookup

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- Interleaved step-by-step lookup mirroring SQLite 3.54.1 `jsonLookupStep`:
- On `.`: parses the `.key` step first, then checks `.map`; on wrong container or
  missing key, returns `.ok none` without parsing the remaining tail.
- On `[`: checks `.list` BEFORE parsing the bracket body (`if (x != JSONB_ARRAY)
  return JSON_LOOKUP_NOTFOUND`); on out-of-bounds, `[#]`, or `[#-0]`, returns
  `.ok none` without parsing the remaining tail. -/
def resolveCharsLazyAux (encodeKey : String → Key) :
    Nat → KeyedRawJson Key Scalar → Nat → List Char →
      Except PathError (Option (KeyedRawJson Key Scalar))
  | 0, _, pos, _ => .error (.unexpectedChar pos '\x00')
  | fuel + 1, root, pos, cs =>
    match cs with
    | [] => .ok (some root)
    | c :: rest =>
      if c == '\x00' then .error (.nulInPath pos)
      else if c == '.' then
        match parseDotStep (pos + 1) rest with
        | .error e => .error e
        | .ok (step, pos', tail) =>
          match resolveStepBy encodeKey root step with
          | none => .ok none
          | some child => resolveCharsLazyAux encodeKey fuel child pos' tail
      else if c == '[' then
        match root with
        | .list _ =>
          match parseBracketStep (pos + 1) rest with
          | .error e => .error e
          | .ok (step, pos', tail) =>
            match resolveStepBy encodeKey root step with
            | none => .ok none
            | some child => resolveCharsLazyAux encodeKey fuel child pos' tail
        | _ => .ok none
      else
        .error (.unexpectedChar pos c)

/-- Observed SQLite 3.54.1 interleaved lookup from raw path text over `KeyedRawJson`. -/
def resolveTextLazyBy (encodeKey : String → Key) (root : KeyedRawJson Key Scalar)
    (text : String) : Except PathError (Option (KeyedRawJson Key Scalar)) :=
  match text.toList with
  | c :: rest =>
    if c == '$' then resolveCharsLazyAux encodeKey (rest.length + 1) root 1 rest
    else .error .missingRoot
  | [] => .error .missingRoot

/-- Observed SQLite 3.54.1 interleaved lookup from raw path text over `RawJson`. -/
def resolveTextLazy (root : RawJson Scalar) (text : String) :
    Except PathError (Option (RawJson Scalar)) :=
  resolveTextLazyBy id root text

end LazyLookup

end Silmaril.Formats.Sqlite.JsonPath.Parse
