module

public import Silmaril.Formats.JsonPointer.Utf8

/-!
# Duplicate-preserving RFC 8259 JSON AST and parser

Provides `OrderedJson`, a lightweight JSON value representation whose objects retain
exact member order and duplicate member names (unlike `Lean.Json.obj`, which stores
members in a `Std.TreeMap.Raw` and overwrites duplicates during parsing).

Also provides strict RFC 8259 JSON string literal encoding and decoding, reused by
RFC 6901 §5 (JSON string representation of JSON Pointers).
-/

@[expose] public section

namespace Silmaril.Formats.JsonPointer

/-- Strict RFC 8259 JSON string literal decoding errors. -/
inductive JsonStringLiteralError where
  | missingOpeningQuote
  | unterminatedString
  | unescapedControlChar (offset : Nat) (char : Char)
  | invalidEscape (offset : Nat) (char : Char)
  | invalidUnicodeEscape (offset : Nat)
  | loneSurrogate (offset : Nat) (codeUnit : Nat)
  | trailingInput (offset : Nat)
  deriving DecidableEq, BEq, Repr

/-- Duplicate-preserving, order-preserving RFC 8259 JSON value. -/
inductive OrderedJson where
  | null
  | bool (value : Bool)
  | number (lexeme : String)
  | str (value : String)
  | array (elements : List OrderedJson)
  | object (members : List (String × OrderedJson))
  deriving BEq, Repr

namespace JsonStringLiteral

/-- Decode one ASCII hexadecimal digit (`0-9`, `a-f`, `A-F`). -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

/-- Parse four hexadecimal digits as a 16-bit code unit. -/
def parseHex4? : List Char → Option (Nat × List Char)
  | a :: b :: c :: d :: rest => do
    let a ← hexDigit? a
    let b ← hexDigit? b
    let c ← hexDigit? c
    let d ← hexDigit? d
    pure (a * 4096 + b * 256 + c * 16 + d, rest)
  | _ => none

/-- Parse the body of a JSON string after its opening `"` quote, returning the decoded
characters, remaining input, and next character offset. -/
def parseBody (fuel : Nat) (offset : Nat) (acc : List Char) :
    List Char → Except JsonStringLiteralError (List Char × List Char × Nat)
  | [] => .error .unterminatedString
  | '"' :: rest => .ok (acc.reverse, rest, offset + 1)
  | '\\' :: rest =>
    match fuel with
    | 0 => .error .unterminatedString
    | fuel' + 1 =>
      match rest with
      | [] => .error .unterminatedString
      | 'u' :: urest =>
        match parseHex4? urest with
        | none => .error (.invalidUnicodeEscape offset)
        | some (u, afterU) =>
          if 0xD800 ≤ u && u ≤ 0xDBFF then
            match afterU with
            | '\\' :: 'u' :: vrest =>
              match parseHex4? vrest with
              | none => .error (.invalidUnicodeEscape (offset + 6))
              | some (v, afterV) =>
                if 0xDC00 ≤ v && v ≤ 0xDFFF then
                  let cp := 0x10000 + (u - 0xD800) * 0x400 + (v - 0xDC00)
                  parseBody fuel' (offset + 12) (Char.ofNat cp :: acc) afterV
                else
                  .error (.loneSurrogate offset u)
            | _ => .error (.loneSurrogate offset u)
          else if 0xDC00 ≤ u && u ≤ 0xDFFF then
            .error (.loneSurrogate offset u)
          else
            parseBody fuel' (offset + 6) (Char.ofNat u :: acc) afterU
      | e :: erest =>
        let decoded? : Option Char :=
          match e with
          | '"' => some '"'
          | '\\' => some '\\'
          | '/' => some '/'
          | 'b' => some (Char.ofNat 0x08)
          | 'f' => some (Char.ofNat 0x0C)
          | 'n' => some '\n'
          | 'r' => some '\r'
          | 't' => some '\t'
          | _ => none
        match decoded? with
        | some c => parseBody fuel' (offset + 2) (c :: acc) erest
        | none => .error (.invalidEscape (offset + 1) e)
  | c :: rest =>
    match fuel with
    | 0 => .error .unterminatedString
    | fuel' + 1 =>
      if c.toNat < 0x20 then
        .error (.unescapedControlChar offset c)
      else
        parseBody fuel' (offset + 1) (c :: acc) rest

/-- Parse a JSON string literal starting at its opening `"`, returning the decoded string,
remaining input, and next offset. -/
def parsePrefix (fuel : Nat) (offset : Nat) :
    List Char → Except JsonStringLiteralError (String × List Char × Nat)
  | '"' :: rest => do
    let (cs, tail, nextOff) ← parseBody fuel (offset + 1) [] rest
    pure (String.ofList cs, tail, nextOff)
  | _ => .error .missingOpeningQuote

/-- Strictly decode a standalone RFC 8259 JSON string literal (no trailing characters). -/
def decode (s : String) : Except JsonStringLiteralError String := do
  let cs := s.toList
  let (decoded, rest, off) ← parsePrefix (cs.length + 1) 0 cs
  if rest.isEmpty then
    pure decoded
  else
    .error (.trailingInput off)

/-- Encode a single 4-bit nibble as an uppercase hex character. -/
def hexCharUpper (n : Nat) : Char :=
  let d := n &&& 0xF
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

/-- Escape one character inside an RFC 8259 JSON string literal. -/
def escapeChar (c : Char) : List Char :=
  if c == '"' then ['\\', '"']
  else if c == '\\' then ['\\', '\\']
  else if c == Char.ofNat 0x08 then ['\\', 'b']
  else if c == Char.ofNat 0x0C then ['\\', 'f']
  else if c == '\n' then ['\\', 'n']
  else if c == '\r' then ['\\', 'r']
  else if c == '\t' then ['\\', 't']
  else if c.toNat < 0x20 then
    let n := c.toNat
    ['\\', 'u', '0', '0', hexCharUpper (n >>> 4), hexCharUpper n]
  else
    [c]

/-- Encode a `String` as an RFC 8259 JSON string literal (with surrounding quotes). -/
def encode (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap escapeChar) ++ ['"'])

end JsonStringLiteral

namespace OrderedJson

/-- True iff `c` is RFC 8259 JSON whitespace (`0x20`, `0x09`, `0x0A`, `0x0D`). -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Skip leading RFC 8259 JSON whitespace. -/
def skipWs : List Char → List Char
  | c :: cs => if isWs c then skipWs cs else c :: cs
  | [] => []

/-- True iff `c` is an ASCII decimal digit `'0'..'9'`. -/
def isDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- True iff `c` is an ASCII non-zero decimal digit `'1'..'9'`. -/
def isNonZeroDigit (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

/-- Take a maximal prefix of ASCII decimal digits. -/
def takeDigits : List Char → List Char × List Char
  | c :: cs =>
    if isDigit c then
      let (ds, rest) := takeDigits cs
      (c :: ds, rest)
    else
      ([], c :: cs)
  | [] => ([], [])

/-- Parse an optional RFC 8259 exponent (`[eE][+-]?[0-9]+`). -/
def parseExponent : List Char → Except String (List Char × List Char)
  | e :: r =>
    if e == 'e' || e == 'E' then
      let (sgn, r') :=
        match r with
        | '+' :: r'' => (['+'], r'')
        | '-' :: r'' => (['-'], r'')
        | _ => ([], r)
      match r' with
      | c :: r'' =>
        if isDigit c then
          let (ds, rest) := takeDigits r''
          .ok (e :: (sgn ++ c :: ds), rest)
        else
          .error "expected digit in exponent"
      | [] => .error "unexpected end of input in exponent"
    else
      .ok ([], e :: r)
  | [] => .ok ([], [])

/-- Parse an exact RFC 8259 number lexeme. -/
def parseNumber (input : List Char) : Except String (String × List Char) := do
  let (sign, rest) :=
    match input with
    | '-' :: r => (['-'], r)
    | _ => ([], input)
  let (whole, rest) ←
    match rest with
    | '0' :: r => .ok (['0'], r)
    | c :: r =>
      if isNonZeroDigit c then
        let (ds, r') := takeDigits r
        .ok (c :: ds, r')
      else
        .error "invalid JSON number"
    | [] => .error "unexpected end of input"
  let (frac, rest) ←
    match rest with
    | '.' :: c :: r =>
      if isDigit c then
        let (ds, r') := takeDigits r
        .ok ('.' :: c :: ds, r')
      else
        .error "expected digit after decimal point"
    | '.' :: [] => .error "unexpected end of input after decimal point"
    | _ => .ok ([], rest)
  let (expo, rest) ← parseExponent rest
  pure (String.ofList (sign ++ whole ++ frac ++ expo), rest)

mutual
  /-- Fuel-bounded recursive-descent parser for a single RFC 8259 JSON value. -/
  def parseValue : Nat → List Char → Except String (OrderedJson × List Char)
    | 0, _ => .error "JSON nesting/fuel limit exceeded"
    | fuel + 1, input =>
      match skipWs input with
      | 'n' :: 'u' :: 'l' :: 'l' :: r => .ok (.null, r)
      | 't' :: 'r' :: 'u' :: 'e' :: r => .ok (.bool true, r)
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => .ok (.bool false, r)
      | '"' :: _ =>
        let trimmed := skipWs input
        match JsonStringLiteral.parsePrefix (trimmed.length + 1) 0 trimmed with
        | .ok (s, r, _) => .ok (.str s, r)
        | .error e => .error s!"invalid JSON string: {repr e}"
      | '[' :: r => do
        let (elems, rest) ← parseArray fuel r
        pure (.array elems, rest)
      | '{' :: r => do
        let (members, rest) ← parseObject fuel r
        pure (.object members, rest)
      | other => do
        let (lexeme, rest) ← parseNumber other
        pure (.number lexeme, rest)

  /-- Fuel-bounded recursive-descent parser for a JSON array body after `[`. -/
  def parseArray : Nat → List Char → Except String (List OrderedJson × List Char)
    | 0, _ => .error "JSON nesting/fuel limit exceeded"
    | fuel + 1, input =>
      match skipWs input with
      | ']' :: r => .ok ([], r)
      | other => do
        let (v, r) ← parseValue fuel other
        match skipWs r with
        | ']' :: r' => .ok ([v], r')
        | ',' :: r' =>
          match skipWs r' with
          | ']' :: _ => .error "trailing comma in JSON array"
          | r'' => do
            let (vs, rest) ← parseArray fuel r''
            pure (v :: vs, rest)
        | _ => .error "expected ',' or ']' in JSON array"

  /-- Fuel-bounded recursive-descent parser for a JSON object body after `{`.
  Preserves exact member order and duplicate member names. -/
  def parseObject : Nat → List Char → Except String (List (String × OrderedJson) × List Char)
    | 0, _ => .error "JSON nesting/fuel limit exceeded"
    | fuel + 1, input =>
      match skipWs input with
      | '}' :: r => .ok ([], r)
      | other => do
        let (key, r) ←
          match JsonStringLiteral.parsePrefix (other.length + 1) 0 other with
          | .ok (s, r', _) => .ok (s, r')
          | .error e => .error s!"invalid JSON object key: {repr e}"
        let r ←
          match skipWs r with
          | ':' :: r' => .ok r'
          | _ => .error "expected ':' after JSON object key"
        let (v, r) ← parseValue fuel r
        match skipWs r with
        | '}' :: r' => .ok ([(key, v)], r')
        | ',' :: r' =>
          match skipWs r' with
          | '}' :: _ => .error "trailing comma in JSON object"
          | r'' => do
            let (vs, rest) ← parseObject fuel r''
            pure ((key, v) :: vs, rest)
        | _ => .error "expected ',' or '}' in JSON object"
end

/-- Parse a complete RFC 8259 JSON text into `OrderedJson`, preserving member order
and duplicate keys. Rejects trailing non-whitespace input. -/
def parse (text : String) : Except String OrderedJson := do
  let cs := text.toList
  let (val, rest) ← parseValue (cs.length * 2 + 2) cs
  if (skipWs rest).isEmpty then
    pure val
  else
    .error "trailing characters after JSON value"

end OrderedJson

end Silmaril.Formats.JsonPointer
