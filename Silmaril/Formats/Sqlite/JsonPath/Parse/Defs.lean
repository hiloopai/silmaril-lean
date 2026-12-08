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

/-! ## Sub-parsers with suffix-length guarantees -/

/-- Consume characters of a bare label up to `.`, `[`, `\x00`, or end of input. -/
def takeBareLabel (pos : Nat) : List Char → List Char × Nat × List Char
  | [] => ([], pos, [])
  | c :: rest =>
    if c == '.' || c == '[' || c == '\x00' then
      ([], pos, c :: rest)
    else
      let (acc, pos', tail) := takeBareLabel (pos + 1) rest
      (c :: acc, pos', tail)

theorem takeBareLabel_length_le (pos : Nat) (cs : List Char) :
    (takeBareLabel pos cs).2.2.length ≤ cs.length := by
  induction cs generalizing pos with
  | nil => simp [takeBareLabel]
  | cons c rest ih =>
    simp only [takeBareLabel]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (pos + 1)) (Nat.le_succ _)

/-- Parse a 4-hex-digit `\uXXXX` code unit value. -/
def parseHex4 : List Char → Option (Nat × List Char)
  | h1 :: h2 :: h3 :: h4 :: rest =>
    match hexDigitVal? h1, hexDigitVal? h2, hexDigitVal? h3, hexDigitVal? h4 with
    | some d1, some d2, some d3, some d4 =>
      some (d1 * 4096 + d2 * 256 + d3 * 16 + d4, rest)
    | _, _, _, _ => none
  | _ => none

theorem parseHex4_length_lt {cs : List Char} {v : Nat} {tail : List Char}
    (h : parseHex4 cs = some (v, tail)) : tail.length < cs.length := by
  match cs with
  | _ :: _ :: _ :: _ :: rest =>
    simp only [parseHex4] at h
    split at h
    · cases h; simp
    · cases h
  | [] | [_] | [_, _] | [_, _, _] => cases h

/-- Parse a 2-hex-digit `\xXX` byte value. -/
def parseHex2 : List Char → Option (Nat × List Char)
  | h1 :: h2 :: rest =>
    match hexDigitVal? h1, hexDigitVal? h2 with
    | some d1, some d2 => some (d1 * 16 + d2, rest)
    | _, _ => none
  | _ => none

theorem parseHex2_length_lt {cs : List Char} {v : Nat} {tail : List Char}
    (h : parseHex2 cs = some (v, tail)) : tail.length < cs.length := by
  match cs with
  | _ :: _ :: rest =>
    simp only [parseHex2] at h
    split at h
    · cases h; simp
    · cases h
  | [] | [_] => cases h

/-- Decode one backslash escape inside a SQLite quoted member label, following
`jsonUnescapeOneChar` in SQLite 3.54.1 (`src/json.c`).
Input `cs` starts immediately after `'\\'`. -/
def parseQuotedEscape (pos : Nat) : List Char → Except PathError (Char × Nat × List Char)
  | [] => .error (.unterminatedQuote pos)
  | '"' :: rest => .ok ('"', pos + 1, rest)
  | '\\' :: rest => .ok ('\\', pos + 1, rest)
  | '/' :: rest => .ok ('/', pos + 1, rest)
  | '\'' :: rest => .ok ('\'', pos + 1, rest)
  | 'b' :: rest => .ok ('\x08', pos + 1, rest)
  | 'f' :: rest => .ok ('\x0c', pos + 1, rest)
  | 'n' :: rest => .ok ('\n', pos + 1, rest)
  | 'r' :: rest => .ok ('\r', pos + 1, rest)
  | 't' :: rest => .ok ('\t', pos + 1, rest)
  | 'v' :: rest => .ok ('\x0b', pos + 1, rest)
  | '0' :: rest =>
    -- SQLite 3.54.1 JSON5 rule: `\0` must not be followed by an ASCII digit.
    match rest with
    | d :: _ =>
      if isAsciiDigit d then .error (.invalidEscape pos)
      else .ok ('\x00', pos + 1, rest)
    | [] => .ok ('\x00', pos + 1, [])
  | 'x' :: rest =>
    match parseHex2 rest with
    | some (v, tail) => .ok (Char.ofNat v, pos + 3, tail)
    | none => .error (.invalidEscape pos)
  | 'u' :: rest =>
    match parseHex4 rest with
    | none => .error (.invalidEscape pos)
    | some (v, tail) =>
      if 0xD800 ≤ v && v ≤ 0xDBFF then
        -- High surrogate: check for paired low surrogate `\uDC00..\uDFFF`
        match tail with
        | '\\' :: 'u' :: tail2 =>
          match parseHex4 tail2 with
          | some (vlo, tail3) =>
            if 0xDC00 ≤ vlo && vlo ≤ 0xDFFF then
              let cp := ((v - 0xD800) * 1024) + (vlo - 0xDC00) + 0x10000
              .ok (Char.ofNat cp, pos + 11, tail3)
            else
              .error (.invalidEscape pos)
          | none => .error (.invalidEscape pos)
        | _ => .error (.invalidEscape pos)
      else if 0xDC00 ≤ v && v ≤ 0xDFFF then
        .error (.invalidEscape pos)
      else
        .ok (Char.ofNat v, pos + 5, tail)
  | _ :: _ => .error (.invalidEscape pos)

theorem parseQuotedEscape_length_lt {pos : Nat} {cs : List Char} {ch : Char}
    {pos' : Nat} {tail : List Char}
    (h : parseQuotedEscape pos cs = .ok (ch, pos', tail)) :
    tail.length < cs.length := by
  match cs with
  | [] => cases h
  | '"' :: rest | '\\' :: rest | '/' :: rest | '\'' :: rest
  | 'b' :: rest | 'f' :: rest | 'n' :: rest | 'r' :: rest
  | 't' :: rest | 'v' :: rest =>
    cases h; exact Nat.lt_succ_self _
  | '0' :: rest =>
    simp only [parseQuotedEscape] at h
    cases rest with
    | nil => cases h; simp
    | cons d rest' =>
      by_cases hd : isAsciiDigit d = true
      · simp [hd] at h
      · simp [hd] at h; rcases h with ⟨_, _, rfl⟩; simp
  | 'x' :: rest =>
    simp only [parseQuotedEscape] at h
    cases hhex : parseHex2 rest with
    | none => simp [hhex] at h
    | some res =>
      rcases res with ⟨v, t⟩
      simp only [hhex, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      have hlt := parseHex2_length_lt hhex
      simp; omega
  | 'u' :: rest =>
    simp only [parseQuotedEscape] at h
    cases hhex : parseHex4 rest with
    | none => simp [hhex] at h
    | some res =>
      rcases res with ⟨v, t⟩
      simp only [hhex] at h
      have hlt1 := parseHex4_length_lt hhex
      by_cases hhi : (0xD800 ≤ v && v ≤ 0xDBFF) = true
      · simp only [hhi, ↓reduceIte] at h
        cases t with
        | nil => cases h
        | cons c1 t1 =>
          cases c1 with
          | mk _ _ =>
            split at h
            · rename_i tail2
              cases hhex2 : parseHex4 tail2 with
              | none => simp [hhex2] at h
              | some res2 =>
                rcases res2 with ⟨vlo, t3⟩
                simp only [hhex2] at h
                have hlt2 := parseHex4_length_lt hhex2
                by_cases hlo : (0xDC00 ≤ vlo && vlo ≤ 0xDFFF) = true
                · simp only [hlo, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, _, rfl⟩
                  simp at hlt1 ⊢; omega
                · simp [hlo] at h
            · cases h
      · simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlo : (0xDC00 ≤ v && v ≤ 0xDFFF) = true
        · simp [hlo] at h
        · simp only [hlo, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl⟩
          simp; omega
  | c :: rest =>
    simp only [parseQuotedEscape] at h
    split at h <;> cases h

/-- Parse the body of a quoted member label after the opening `'"'`. -/
def parseQuotedBody (pos : Nat) (cs : List Char) :
    Except PathError (List Char × Nat × List Char) :=
  match cs with
  | [] => .error (.unterminatedQuote pos)
  | '\x00' :: _ => .error (.nulInPath pos)
  | '"' :: rest => .ok ([], pos + 1, rest)
  | '\\' :: rest =>
    match h : parseQuotedEscape (pos + 1) rest with
    | .error e => .error e
    | .ok (ch, pos', tail) =>
      have _ : tail.length < rest.length := parseQuotedEscape_length_lt h
      match parseQuotedBody pos' tail with
      | .error e => .error e
      | .ok (chs, pos'', tail') => .ok (ch :: chs, pos'', tail')
  | c :: rest =>
    match parseQuotedBody (pos + 1) rest with
    | .error e => .error e
    | .ok (chs, pos', tail) => .ok (c :: chs, pos', tail)
termination_by cs.length

theorem parseQuotedBody_length_lt {pos : Nat} {cs : List Char} {chs : List Char}
    {pos' : Nat} {tail : List Char}
    (h : parseQuotedBody pos cs = .ok (chs, pos', tail)) :
    tail.length < cs.length := by
  match cs with
  | [] => simp [parseQuotedBody] at h
  | '\x00' :: _ => simp [parseQuotedBody] at h
  | '"' :: rest =>
    simp only [parseQuotedBody, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl⟩
    exact Nat.lt_succ_self _
  | '\\' :: rest =>
    rw [parseQuotedBody] at h
    cases hesc : parseQuotedEscape (pos + 1) rest with
    | error e => simp [hesc] at h
    | ok res =>
      rcases res with ⟨ch, pos1, tail1⟩
      simp only [hesc] at h
      have hlt1 : tail1.length < rest.length := parseQuotedEscape_length_lt hesc
      cases hbody : parseQuotedBody pos1 tail1 with
      | error e => simp [hbody] at h
      | ok res2 =>
        rcases res2 with ⟨chs2, pos2, tail2⟩
        simp only [hbody, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        have hlt2 : tail2.length < tail1.length := parseQuotedBody_length_lt hbody
        simp; omega
  | c :: rest =>
    rw [parseQuotedBody] at h
    split at h
    · cases h
    · cases h
    · cases h; exact Nat.lt_succ_self _
    · rename_i rest'
      cases hesc : parseQuotedEscape (pos + 1) rest' with
      | error e => simp [hesc] at h
      | ok res =>
        rcases res with ⟨ch, pos1, tail1⟩
        simp only [hesc] at h
        have hlt1 : tail1.length < rest'.length := parseQuotedEscape_length_lt hesc
        cases hbody : parseQuotedBody pos1 tail1 with
        | error e => simp [hbody] at h
        | ok res2 =>
          rcases res2 with ⟨chs2, pos2, tail2⟩
          simp only [hbody, Except.ok.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl⟩
          have hlt2 : tail2.length < tail1.length := parseQuotedBody_length_lt hbody
          simp; omega
    · rename_i _ rest' _ _ _
      cases hbody : parseQuotedBody (pos + 1) rest' with
      | error e => simp [hbody] at h
      | ok res2 =>
        rcases res2 with ⟨chs2, pos2, tail2⟩
        simp only [hbody, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        have hlt2 : tail2.length < rest'.length := parseQuotedBody_length_lt hbody
        simp; omega
termination_by cs.length

/-- Parse one `.` step starting immediately after `'.'`. -/
def parseDotStep (pos : Nat) : List Char → Except PathError (Step × Nat × List Char)
  | [] => .error (.emptyBareLabel pos)
  | '\x00' :: _ => .error (.nulInPath pos)
  | '"' :: rest =>
    match parseQuotedBody (pos + 1) rest with
    | .error e => .error e
    | .ok (chs, pos', tail) => .ok (.quotedLabel (String.ofList chs), pos', tail)
  | c :: rest =>
    if c == '.' || c == '[' then
      .error (.emptyBareLabel pos)
    else
      let (acc, pos', tail) := takeBareLabel (pos + 1) rest
      .ok (.bareLabel (String.ofList (c :: acc)), pos', tail)

theorem parseDotStep_length_lt {pos : Nat} {cs : List Char} {step : Step}
    {pos' : Nat} {tail : List Char}
    (h : parseDotStep pos cs = .ok (step, pos', tail)) :
    tail.length < cs.length := by
  match cs with
  | [] => cases h
  | '\x00' :: _ => cases h
  | '"' :: rest =>
    simp only [parseDotStep] at h
    cases hbody : parseQuotedBody (pos + 1) rest with
    | error e => simp [hbody] at h
    | ok res =>
      rcases res with ⟨chs, pos1, tail1⟩
      simp only [hbody, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      have hlt := parseQuotedBody_length_lt hbody
      simp; omega
  | c :: rest =>
    unfold parseDotStep at h
    split at h
    · cases h
    · cases h
    · rename_i rest'
      cases hbody : parseQuotedBody (pos + 1) rest' with
      | error e => simp [hbody] at h
      | ok res =>
        rcases res with ⟨chs, pos1, tail1⟩
        simp only [hbody, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        have hlt := parseQuotedBody_length_lt hbody
        simp; omega
    · rename_i c' rest' _ _
      by_cases hbad : (c' == '.' || c' == '[') = true
      · simp [hbad] at h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        have hle := takeBareLabel_length_le (pos + 1) rest'
        simp; omega

/-- Consume one or more ASCII decimal digits into a `Nat`. -/
def parseDigitsAux (pos acc : Nat) : List Char → Nat × Nat × List Char
  | [] => (acc, pos, [])
  | c :: rest =>
    if isAsciiDigit c then
      parseDigitsAux (pos + 1) (acc * 10 + (c.toNat - '0'.toNat)) rest
    else
      (acc, pos, c :: rest)

theorem parseDigitsAux_length_le (pos acc : Nat) (cs : List Char) :
    (parseDigitsAux pos acc cs).2.2.length ≤ cs.length := by
  induction cs generalizing pos acc with
  | nil => simp [parseDigitsAux]
  | cons c rest ih =>
    simp only [parseDigitsAux]
    split
    · exact Nat.le_trans (ih (pos + 1) _) (Nat.le_succ _)
    · exact Nat.le_refl _

/-- Parse one `[` step starting immediately after `'['`. -/
def parseBracketStep (pos : Nat) : List Char → Except PathError (Step × Nat × List Char)
  | [] => .error (.unterminatedBracket pos)
  | '\x00' :: _ => .error (.nulInPath pos)
  | '#' :: ']' :: rest => .ok (.append, pos + 2, rest)
  | '#' :: '-' :: d :: rest =>
    if isAsciiDigit d then
      let (n, pos', tail) := parseDigitsAux (pos + 3) (d.toNat - '0'.toNat) rest
      match tail with
      | ']' :: after => .ok (.fromEnd n, pos' + 1, after)
      | [] => .error (.unterminatedBracket pos')
      | '\x00' :: _ => .error (.nulInPath pos')
      | _ :: _ => .error (.invalidArrayIndex pos')
    else
      .error (.invalidArrayIndex (pos + 2))
  | '#' :: _ => .error (.invalidArrayIndex (pos + 1))
  | d :: rest =>
    if isAsciiDigit d then
      let (n, pos', tail) := parseDigitsAux (pos + 1) (d.toNat - '0'.toNat) rest
      match tail with
      | ']' :: after => .ok (.index n, pos' + 1, after)
      | [] => .error (.unterminatedBracket pos')
      | '\x00' :: _ => .error (.nulInPath pos')
      | _ :: _ => .error (.invalidArrayIndex pos')
    else
      .error (.invalidArrayIndex pos)

theorem parseBracketStep_length_lt {pos : Nat} {cs : List Char} {step : Step}
    {pos' : Nat} {tail : List Char}
    (h : parseBracketStep pos cs = .ok (step, pos', tail)) :
    tail.length < cs.length := by
  unfold parseBracketStep at h
  split at h
  · cases h
  · cases h
  · cases h; simp; omega
  · rename_i d rest'
    by_cases hd : isAsciiDigit d = true
    · simp only [hd, ↓reduceIte] at h
      have hle := parseDigitsAux_length_le (pos + 3) (d.toNat - '0'.toNat) rest'
      generalize parseDigitsAux (pos + 3) (d.toNat - '0'.toNat) rest' = res at h hle
      rcases res with ⟨n, pos1, tail1⟩
      match tail1 with
      | ']' :: after =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        simp at hle ⊢; omega
      | [] | '\x00' :: _ => cases h
      | c :: after =>
        simp only at h
        split at h <;> cases h
    · simp [hd] at h
  · cases h
  · rename_i d rest' _ _ _ _
    by_cases hd : isAsciiDigit d = true
    · simp only [hd, ↓reduceIte] at h
      have hle := parseDigitsAux_length_le (pos + 1) (d.toNat - '0'.toNat) rest'
      generalize parseDigitsAux (pos + 1) (d.toNat - '0'.toNat) rest' = res at h hle
      rcases res with ⟨n, pos1, tail1⟩
      match tail1 with
      | ']' :: after =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl⟩
        simp at hle ⊢; omega
      | [] | '\x00' :: _ => cases h
      | c :: after =>
        simp only at h
        split at h <;> cases h
    · simp [hd] at h

/-! ## Declared strict path parser -/

/-- Parse zero or more path steps after the leading `$`. -/
def parseSteps (pos : Nat) (cs : List Char) : Except PathError Path :=
  match cs with
  | [] => .ok []
  | '\x00' :: _ => .error (.nulInPath pos)
  | '.' :: rest =>
    match h : parseDotStep (pos + 1) rest with
    | .error e => .error e
    | .ok (step, pos', tail) =>
      have _ : tail.length < rest.length := parseDotStep_length_lt h
      match parseSteps pos' tail with
      | .error e => .error e
      | .ok steps => .ok (step :: steps)
  | '[' :: rest =>
    match h : parseBracketStep (pos + 1) rest with
    | .error e => .error e
    | .ok (step, pos', tail) =>
      have _ : tail.length < rest.length := parseBracketStep_length_lt h
      match parseSteps pos' tail with
      | .error e => .error e
      | .ok steps => .ok (step :: steps)
  | c :: _ => .error (.unexpectedChar pos c)
termination_by cs.length

/-- Parse a full SQLite JSON path string according to the declared grammar.
Requires a leading `$` and full input consumption. -/
def parsePath (text : String) : Except PathError Path :=
  match text.toList with
  | '$' :: rest => parseSteps 1 rest
  | _ => .error .missingRoot

/-! ## Canonical path renderer -/

/-- Escape one character inside a SQLite quoted member label. -/
def escapeQuotedChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x0b' => "\\v"
  | _ => String.singleton c

/-- Escape a member name for `."..."` syntax. -/
def escapeQuotedLabel (name : String) : String :=
  String.join (name.toList.map escapeQuotedChar)

/-- Render one SQLite path step. If a `bareLabel` does not satisfy `validBareLabel`,
it is rendered in quoted form so the output remains syntactically valid. -/
def renderStep : Step → String
  | .bareLabel name =>
    if validBareLabel name then "." ++ name
    else ".\"" ++ escapeQuotedLabel name ++ "\""
  | .quotedLabel name => ".\"" ++ escapeQuotedLabel name ++ "\""
  | .index i => "[" ++ toString i ++ "]"
  | .fromEnd n => "[#-" ++ toString n ++ "]"
  | .append => "[#]"

/-- Render a full SQLite JSON path starting with `$`. -/
def renderPath (path : Path) : String :=
  "$" ++ String.join (path.map renderStep)

/-! ## Observed SQLite 3.54.1 interleaved (lazy) lookup -/

section LazyLookup

variable {Key : Type v} {Scalar : Type u} [BEq Key]

/-- Interleaved step-by-step lookup mirroring SQLite 3.54.1 `jsonLookupStep`:
- On `.`: parses the `.key` step first, then checks `.map`; on wrong container or
  missing key, returns `.ok none` without parsing the remaining tail.
- On `[`: checks `.list` BEFORE parsing the bracket body (`if (x != JSONB_ARRAY)
  return JSON_LOOKUP_NOTFOUND`); on out-of-bounds, `[#]`, or `[#-0]`, returns
  `.ok none` without parsing the remaining tail. -/
def resolveCharsLazyBy (encodeKey : String → Key) (root : KeyedRawJson Key Scalar)
    (pos : Nat) (cs : List Char) : Except PathError (Option (KeyedRawJson Key Scalar)) :=
  match cs with
  | [] => .ok (some root)
  | '\x00' :: _ => .error (.nulInPath pos)
  | '.' :: rest =>
    match h : parseDotStep (pos + 1) rest with
    | .error e => .error e
    | .ok (step, pos', tail) =>
      have _ : tail.length < rest.length := parseDotStep_length_lt h
      match resolveStepBy encodeKey root step with
      | none => .ok none
      | some child => resolveCharsLazyBy encodeKey child pos' tail
  | '[' :: rest =>
    match root with
    | .list _ =>
      match h : parseBracketStep (pos + 1) rest with
      | .error e => .error e
      | .ok (step, pos', tail) =>
        have _ : tail.length < rest.length := parseBracketStep_length_lt h
        match resolveStepBy encodeKey root step with
        | none => .ok none
        | some child => resolveCharsLazyBy encodeKey child pos' tail
    | _ => .ok none
  | c :: _ => .error (.unexpectedChar pos c)
termination_by cs.length

/-- Observed SQLite 3.54.1 interleaved lookup from raw path text over `KeyedRawJson`. -/
def resolveTextLazyBy (encodeKey : String → Key) (root : KeyedRawJson Key Scalar)
    (text : String) : Except PathError (Option (KeyedRawJson Key Scalar)) :=
  match text.toList with
  | '$' :: rest => resolveCharsLazyBy encodeKey root 1 rest
  | _ => .error .missingRoot

/-- Observed SQLite 3.54.1 interleaved lookup from raw path text over `RawJson`. -/
def resolveTextLazy (root : RawJson Scalar) (text : String) :
    Except PathError (Option (RawJson Scalar)) :=
  resolveTextLazyBy id root text

end LazyLookup

end Silmaril.Formats.Sqlite.JsonPath.Parse
