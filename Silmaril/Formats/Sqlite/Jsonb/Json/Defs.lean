module

public import Silmaril.Formats.Sqlite.Jsonb.Defs
public import Silmaril.Formats.Json.Tree.Defs

/-! # Faithful JSON tree correspondence for SQLite JSONB

Connects `Silmaril.Formats.Sqlite.Jsonb.Node` to the existing faithful JSON tree
`Silmaril.Formats.Json.Tree.Rfc` (`Silmaril.Formats.Json.Tree.Defs`), which
preserves object member order, duplicate keys, exact `Json.Decimal` numbers
(including `-0` and trailing coefficient zeros), and UTF-16 `Json.Units`
(including lone surrogate escapes).

No lossy `Lean.Json` projection is used.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb.Json

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Json (Decimal Units Tree)

/-! ## Exact ASCII base-10 digit codec for `Nat` -/

/-- Base-10 ASCII digit bytes for positive `n` (with fuel). -/
def natDigitsPosAux : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    if n < 10 then [UInt8.ofNat (0x30 + n)]
    else natDigitsPosAux fuel (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]

/-- Exact canonical base-10 ASCII digits of `n` (no leading zeros except `"0"`). -/
def natDigits (n : Nat) : List UInt8 :=
  if n == 0 then [0x30]
  else natDigitsPosAux (n + 1) n

/-- Parse a non-empty list of ASCII digits as a `Nat`. -/
def parseNatDigitsAux (acc : Nat) : List UInt8 → Option Nat
  | [] => some acc
  | b :: rest =>
    if isAsciiDigit b then
      parseNatDigitsAux (acc * 10 + (b.toNat - 0x30)) rest
    else none

/-- Parse a non-empty list of ASCII digits as a `Nat`. -/
def parseNatDigits? : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    if isAsciiDigit b then parseNatDigitsAux (b.toNat - 0x30) rest
    else none

/-! ## Exact UTF-16 `Json.Units` ↔ JSONB `TEXTJ` / `TEXT` / `TEXTRAW` -/

/-- Lowercase ASCII hex digit for `n < 16`. -/
def hexNibble (n : Nat) : UInt8 :=
  UInt8.ofNat (if n < 10 then 0x30 + n else 0x57 + n)

/-- Parse an ASCII hex digit (`0-9`, `a-f`, `A-F`) to `0..15`. -/
def hexDigitVal? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b.toNat && b.toNat ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b.toNat && b.toNat ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b.toNat && b.toNat ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- Encode a single UTF-16 code unit as `\uXXXX` (6 ASCII bytes), matching `Json.quote`. -/
def encodeUnitEscape (u : UInt16) : List UInt8 :=
  let n := u.toNat
  [0x5c, 0x75,
   hexNibble (n / 4096 % 16),
   hexNibble (n / 256 % 16),
   hexNibble (n / 16 % 16),
   hexNibble (n % 16)]

/-- Encode `Json.Units` as a `JSONB_TEXTJ` payload (preserves lone surrogates verbatim). -/
def unitsToTextJBytes (units : Units) : Bytes :=
  Bytes.ofList (units.flatMap encodeUnitEscape)

/-- Decode a 4-hex-digit `\uXXXX` escape into a `UInt16`. -/
def decodeHex4? (h0 h1 h2 h3 : UInt8) : Option UInt16 := do
  let d0 ← hexDigitVal? h0
  let d1 ← hexDigitVal? h1
  let d2 ← hexDigitVal? h2
  let d3 ← hexDigitVal? h3
  pure (UInt16.ofNat (d0 * 4096 + d1 * 256 + d2 * 16 + d3))

/-- Decode a `JSONB_TEXTJ` payload (unquoted JSON string body with RFC 8259 escapes
and UTF-8 literal runs) into `Json.Units`. -/
def decodeTextJUnitsAux : List UInt8 → List UInt8 → Option Units
  | acc, [] =>
    if acc.isEmpty then some []
    else (String.fromUTF8? (Bytes.ofList acc.reverse).data).map Silmaril.Formats.Json.stringUnits
  | acc, 0x5c :: rest => do
    let prefixUnits ←
      if acc.isEmpty then some []
      else (String.fromUTF8? (Bytes.ofList acc.reverse).data).map Silmaril.Formats.Json.stringUnits
    match rest with
    | 0x22 :: tail => (prefixUnits ++ [0x0022] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x5c :: tail => (prefixUnits ++ [0x005c] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x2f :: tail => (prefixUnits ++ [0x002f] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x62 :: tail => (prefixUnits ++ [0x0008] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x66 :: tail => (prefixUnits ++ [0x000c] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x6e :: tail => (prefixUnits ++ [0x000a] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x72 :: tail => (prefixUnits ++ [0x000d] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x74 :: tail => (prefixUnits ++ [0x0009] ++ ·) <$> decodeTextJUnitsAux [] tail
    | 0x75 :: h0 :: h1 :: h2 :: h3 :: tail => do
      let u ← decodeHex4? h0 h1 h2 h3
      let tailUnits ← decodeTextJUnitsAux [] tail
      pure (prefixUnits ++ [u] ++ tailUnits)
    | _ => none
  | acc, b :: rest =>
    if isTextOkByte b then decodeTextJUnitsAux (b :: acc) rest
    else none

/-- Decode a JSONB text payload into `Json.Units`.
Supports `TEXT`, `TEXTJ`, and `TEXTRAW`; `TEXT5` (JSON5 escapes) returns `none`
for the strict RFC 8259 tree projection. Invalid UTF-8 in `TEXT`/`TEXTJ`/`TEXTRAW`
returns `none`. -/
def textToUnits? (kind : TextKind) (payload : Bytes) : Option Units :=
  match kind with
  | .text =>
    if validTextPayload payload.toList then
      (String.fromUTF8? payload.data).map Silmaril.Formats.Json.stringUnits
    else none
  | .textJ => decodeTextJUnitsAux [] payload.toList
  | .textRaw => (String.fromUTF8? payload.data).map Silmaril.Formats.Json.stringUnits
  | .text5 => none

/-! ## Exact `Json.Decimal` ↔ JSONB `INT` / `FLOAT` -/

/-- Encode a `Json.Decimal` (used when `d.exponent = 0`) as a `JSONB_INT` payload. -/
def intDecimalBytes (d : Decimal) : Bytes :=
  let digits := natDigits d.coefficient
  Bytes.ofList (if d.negative then 0x2d :: digits else digits)

/-- Encode a `Json.Decimal` (used when `d.exponent ≠ 0`) as a `JSONB_FLOAT` payload:
`[-]? <coeff> e [-]? <exp>`. -/
def floatDecimalBytes (d : Decimal) : Bytes :=
  let sign := if d.negative then [0x2d] else []
  let coeff := natDigits d.coefficient
  let expBytes :=
    if d.exponent < 0 then 0x2d :: natDigits d.exponent.natAbs
    else natDigits d.exponent.toNat
  Bytes.ofList (sign ++ coeff ++ (0x65 :: expBytes))

/-- Parse a `JSONB_INT` payload into an exact `Json.Decimal` with `exponent = 0`. -/
def parseIntDecimal? (payload : Bytes) : Option Decimal :=
  let (neg, rest) := match payload.toList with
    | 0x2d :: tail => (true, tail)
    | bs => (false, bs)
  (parseNatDigits? rest).map fun coeff => ⟨neg, coeff, 0⟩

/-- Parse an optional signed exponent after `'e'`/`'E'`. -/
def parseExpPart? (bs : List UInt8) : Option Int :=
  match bs with
  | 0x2b :: rest => (parseNatDigits? rest).map Int.ofNat
  | 0x2d :: rest => (parseNatDigits? rest).map fun n => -(Int.ofNat n)
  | _ => (parseNatDigits? bs).map Int.ofNat

/-- Parse a `JSONB_FLOAT` payload (`[-]? int ('.' frac)? ([eE] [+-]? exp)?`) into
an exact `Json.Decimal`, without binary floating-point rounding. -/
def parseFloatDecimal? (payload : Bytes) : Option Decimal :=
  let (neg, body) := match payload.toList with
    | 0x2d :: tail => (true, tail)
    | bs => (false, bs)
  let intPart := body.takeWhile isAsciiDigit
  let afterInt := body.dropWhile isAsciiDigit
  match parseNatDigits? intPart with
  | none => none
  | some intVal =>
    match afterInt with
    | 0x2e :: afterDot =>
      let fracPart := afterDot.takeWhile isAsciiDigit
      let afterFrac := afterDot.dropWhile isAsciiDigit
      match parseNatDigits? fracPart with
      | none => none
      | some fracVal =>
        let coeff := intVal * 10 ^ fracPart.length + fracVal
        let baseExp : Int := -(Int.ofNat fracPart.length)
        match afterFrac with
        | [] => some ⟨neg, coeff, baseExp⟩
        | 0x65 :: expRest | 0x45 :: expRest =>
          (parseExpPart? expRest).map fun e => ⟨neg, coeff, baseExp + e⟩
        | _ => none
    | 0x65 :: expRest | 0x45 :: expRest =>
      (parseExpPart? expRest).map fun e => ⟨neg, intVal, e⟩
    | _ => none

/-! ## Faithful `Json.Tree.Rfc` ↔ `Jsonb.Node` conversion -/

/-- Convert a `Json.Decimal` to its exact `Jsonb.Node` (`int` if `exponent = 0`, else `float`). -/
def ofDecimal (d : Decimal) : Node :=
  if d.exponent == 0 then .int (intDecimalBytes d)
  else .float (floatDecimalBytes d)

mutual
  /-- Lossless embedding of `Silmaril.Formats.Json.Tree.Rfc` into `Jsonb.Node`.
  Preserves object member order, duplicate keys, exact `Decimal` numbers, and
  UTF-16 `Units` (including lone surrogates). -/
  def ofJsonTree : Tree.Rfc → Node
    | .scalar none => .null
    | .scalar (some (.bool b)) => .bool b
    | .scalar (some (.string u)) => .text .textJ (unitsToTextJBytes u)
    | .scalar (some (.number d)) => ofDecimal d
    | .array items => .array (ofJsonTreeList items)
    | .object members => .object (ofJsonTreeMembers members)

  def ofJsonTreeList : List Tree.Rfc → List Node
    | [] => []
    | x :: xs => ofJsonTree x :: ofJsonTreeList xs

  def ofJsonTreeMembers : List (Units × Tree.Rfc) → List (Key × Node)
    | [] => []
    | (k, v) :: xs => (⟨.textJ, unitsToTextJBytes k⟩, ofJsonTree v) :: ofJsonTreeMembers xs
end

mutual
  /-- Project a `Jsonb.Node` to `Silmaril.Formats.Json.Tree.Rfc`.
  Preserves object member order and duplicate keys. Returns `none` on JSON5-only
  tags (`int5`, `float5`, `text5`), invalid UTF-8 text payloads, or malformed
  numeric payloads. -/
  def toJsonTree? : Node → Option Tree.Rfc
    | .null => some .null
    | .bool b => some (.bool b)
    | .int p => (parseIntDecimal? p).map Tree.number
    | .float p => (parseFloatDecimal? p).map Tree.number
    | .int5 _ | .float5 _ => none
    | .text kind p => (textToUnits? kind p).map Tree.string
    | .array items => (toJsonTreeList? items).map .array
    | .object members => (toJsonTreeMembers? members).map .object

  def toJsonTreeList? : List Node → Option (List Tree.Rfc)
    | [] => some []
    | x :: xs => do
      let t ← toJsonTree? x
      let ts ← toJsonTreeList? xs
      pure (t :: ts)

  def toJsonTreeMembers? : List (Key × Node) → Option (List (Units × Tree.Rfc))
    | [] => some []
    | (k, v) :: xs => do
      let ku ← textToUnits? k.kind k.payload
      let vt ← toJsonTree? v
      let rest ← toJsonTreeMembers? xs
      pure ((ku, vt) :: rest)
end

/-! ## JSON text rendering matching SQLite `jsonTranslateBlobToText` (RFC subset) -/

/-- Escape a UTF-8 `String` for `JSONB_TEXTRAW` rendering. -/
def escapeJsonString (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    match c with
    | '"' => ['\\', '"']
    | '\\' => ['\\', '\\']
    | '\n' => ['\\', 'n']
    | '\r' => ['\\', 'r']
    | '\t' => ['\\', 't']
    | c =>
      if c.toNat < 0x20 then
        let n := c.toNat
        let hex (k : Nat) := Char.ofNat (if k < 10 then 48 + k else 87 + k)
        ['\\', 'u', '0', '0', hex (n / 16 % 16), hex (n % 16)]
      else [c])

/-- Render a JSONB text payload as a quoted JSON string literal, matching
`jsonTranslateBlobToText` for `TEXT`, `TEXTJ`, and `TEXTRAW`. -/
def renderTextKey? (kind : TextKind) (payload : Bytes) : Option String :=
  match kind with
  | .text | .textJ =>
    (String.fromUTF8? payload.data).map fun s => "\"" ++ s ++ "\""
  | .textRaw =>
    (String.fromUTF8? payload.data).map fun s => "\"" ++ escapeJsonString s ++ "\""
  | .text5 => none

mutual
  /-- Render an RFC-compatible `Jsonb.Node` to compact JSON text, matching
  SQLite 3.54.1's `jsonTranslateBlobToText` (and `Silmaril.Formats.Json.Tree.encode`
  on nodes produced by `ofJsonTree`). -/
  def renderJson? : Node → Option String
    | .null => some "null"
    | .bool true => some "true"
    | .bool false => some "false"
    | .int p | .float p => String.fromUTF8? p.data
    | .int5 _ | .float5 _ => none
    | .text kind p => renderTextKey? kind p
    | .array items => (renderArrayItems? items).map fun s => "[" ++ s ++ "]"
    | .object members => (renderObjectMembers? members).map fun s => "{" ++ s ++ "}"

  def renderArrayItems? : List Node → Option String
    | [] => some ""
    | [x] => renderJson? x
    | x :: xs => do
      let sx ← renderJson? x
      let sxs ← renderArrayItems? xs
      pure (sx ++ "," ++ sxs)

  def renderObjectMembers? : List (Key × Node) → Option String
    | [] => some ""
    | [(k, v)] => do
      let sk ← renderTextKey? k.kind k.payload
      let sv ← renderJson? v
      pure (sk ++ ":" ++ sv)
    | (k, v) :: xs => do
      let sk ← renderTextKey? k.kind k.payload
      let sv ← renderJson? v
      let sxs ← renderObjectMembers? xs
      pure (sk ++ ":" ++ sv ++ "," ++ sxs)
end

end Silmaril.Formats.Sqlite.Jsonb.Json
