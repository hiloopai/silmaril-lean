module

public import Silmaril.Formats.Sqlite.Jsonb.Json.Defs

/-! # Feature-gated JSON5-to-RFC normalization for SQLite 3.54.1 JSONB

Implements an explicit, opt-in JSON5-to-RFC 8259 normalization projection for
SQLite 3.54.1 JSONB (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`,
`jsonTranslateBlobToText` lines 216164–216307), while keeping the strict RFC
projection (`Silmaril.Formats.Sqlite.Jsonb.Json.toJsonTree?`) untouched.

Malformed/ambiguous JSON5 payloads and SQLite outputs that are not representable
RFC 8259 values are rejected with an explicit `NormalizeError`:
* `INT5` unsigned magnitude `≥ 2^64` (where SQLite emits the synthetic `9.0e999`
  overflow sentinel) → `.int5Overflow`
* `FLOAT5` whose SQLite-emitted text is not valid RFC 8259 (e.g. leading zeros
  `"00.5"`, `json_valid(_, 1) = 0`) → `.nonRfcFloat5`
* `TEXT5` `\xHH` with non-hex digits (SQLite 3.54.1 quirk: `json_valid(_, 8) = 1`
  on `\xZZ` while `json(...)` emits invalid JSON `"\u00ZZ"`), `\0` followed by an
  ASCII digit, or incomplete/unknown escapes → `.invalidText5Escape`
* Invalid UTF-8 in text runs → `.invalidUtf8`
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb.Json5

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
open Silmaril.Formats.Json (Decimal Units Tree)

/-- Explicit feature gate selecting strict RFC projection vs JSON5-to-RFC normalization. -/
inductive ProjectionMode where
  /-- Strict RFC 8259 projection (`Silmaril.Formats.Sqlite.Jsonb.Json.toJsonTree?`). -/
  | strictRfc
  /-- Normalize valid SQLite 3.54.1 JSON5 tags (`int5`, `float5`, `text5`) when
  SQLite emits representable RFC 8259 text. -/
  | normalizeJson5
  deriving DecidableEq, Repr

/-- Explicit classification of rejected or unrepresentable inputs during JSON5-to-RFC
normalization. -/
inductive NormalizeError where
  | invalidIntPayload (payload : Bytes)
  | invalidFloatPayload (payload : Bytes)
  | invalidInt5Payload (payload : Bytes)
  /-- Unsigned hex magnitude `≥ 2^64`: SQLite 3.54.1 emits synthetic `9.0e999` /
  `-9.0e999` instead of the true integer value. -/
  | int5Overflow (payload : Bytes)
  | invalidFloat5Payload (payload : Bytes)
  /-- Valid `JSONB_FLOAT5` whose SQLite-emitted text is not valid RFC 8259
  (e.g. leading zeros `"00.5"`). -/
  | nonRfcFloat5 (payload : Bytes)
  | invalidTextPayload (kind : TextKind) (payload : Bytes)
  | invalidText5Escape (payload : Bytes)
  | invalidUtf8 (kind : TextKind) (payload : Bytes)
  deriving DecidableEq

/-- `2^64`: upper exclusive bound matching SQLite 3.54.1's `sqlite3_uint64` accumulator
in `jsonTranslateBlobToText` (`case JSONB_INT5`). -/
def int5Limit : Nat := 2 ^ 64

/-- Parse a non-empty list of ASCII hex digits, tracking unsigned magnitude and overflow
(`≥ 2^64`), matching `jsonTranslateBlobToText` lines 216176–216185. -/
def parseHexDigitsAux (acc : Nat) : List UInt8 → Option (Nat × Bool)
  | [] => some (acc, false)
  | b :: rest =>
    match hexDigitVal? b with
    | none => none
    | some d =>
      if acc ≥ 2 ^ 60 then
        -- Still validate remaining bytes are hex digits, matching SQLite's loop
        if rest.all isAsciiHexDigit then some (acc, true) else none
      else
        parseHexDigitsAux (acc * 16 + d) rest

/-- Normalize a `JSONB_INT5` payload (`[-]? 0[xX] <hex>+`) to an exact `Json.Decimal`,
explicitly rejecting magnitudes `≥ 2^64` with `NormalizeError.int5Overflow`. -/
def parseInt5Decimal (payload : Bytes) : Except NormalizeError Decimal :=
  let (neg, body) := match payload.toList with
    | 0x2d :: rest => (true, rest)
    | bs => (false, bs)
  match body with
  | 0x30 :: x :: digits =>
    if (x == 0x78 || x == 0x58) && !digits.isEmpty then
      match parseHexDigitsAux 0 digits with
      | none => .error (.invalidInt5Payload payload)
      | some (_, true) => .error (.int5Overflow payload)
      | some (u, false) => .ok ⟨neg, u, 0⟩
    else
      .error (.invalidInt5Payload payload)
  | _ => .error (.invalidInt5Payload payload)

/-- Insert trailing `'0'` after any `'.'` not followed by an ASCII digit,
matching `jsonTranslateBlobToText` lines 216201–216206. -/
def normalizeFloat5Body : List UInt8 → List UInt8
  | [] => []
  | 0x2e :: [] => [0x2e, 0x30]
  | 0x2e :: next :: rest =>
    if isAsciiDigit next then 0x2e :: normalizeFloat5Body (next :: rest)
    else 0x2e :: 0x30 :: normalizeFloat5Body (next :: rest)
  | b :: rest => b :: normalizeFloat5Body rest

/-- Normalize `JSONB_FLOAT5` bytes as SQLite 3.54.1 `jsonTranslateBlobToText` does
(lines 216189–216207): prepend `'0'` before leading `'.'` and append `'0'` after
trailing/bare `'.'`. -/
def normalizeFloat5Bytes (bs : List UInt8) : List UInt8 :=
  match bs with
  | 0x2d :: 0x2e :: rest => 0x2d :: 0x30 :: normalizeFloat5Body (0x2e :: rest)
  | 0x2d :: rest => 0x2d :: normalizeFloat5Body rest
  | 0x2e :: rest => 0x30 :: normalizeFloat5Body (0x2e :: rest)
  | _ => normalizeFloat5Body bs

/-- Normalize a `JSONB_FLOAT5` payload to an exact `Json.Decimal`.
Rejects malformed `FLOAT5` with `.invalidFloat5Payload`, and rejects valid `FLOAT5`
whose SQLite-emitted text is not valid RFC 8259 (e.g. `"00.5"`) with `.nonRfcFloat5`. -/
def parseFloat5Decimal (payload : Bytes) : Except NormalizeError Decimal :=
  if !validFloatPayload false payload.toList then
    .error (.invalidFloat5Payload payload)
  else
    let norm := normalizeFloat5Bytes payload.toList
    if !validFloatPayload true norm then
      .error (.nonRfcFloat5 payload)
    else
      match parseFloatDecimal? (Bytes.ofList norm) with
      | some d => .ok d
      | none => .error (.nonRfcFloat5 payload)

/-- Decode a `JSONB_TEXT5` payload into UTF-16 `Json.Units`, matching SQLite 3.54.1
`jsonTranslateBlobToText` when SQLite emits valid RFC 8259 text.
Rejects non-hex `\x??` (SQLite 3.54.1's `\xZZ` quirk), `\0` followed by a digit,
unknown/truncated escapes, and invalid UTF-8 runs. -/
def decodeText5UnitsAux (orig : Bytes) : List UInt8 → List UInt8 → Except NormalizeError Units
  | acc, [] =>
    if acc.isEmpty then .ok []
    else match String.fromUTF8? (Bytes.ofList acc.reverse).data with
      | some s => .ok (Silmaril.Formats.Json.stringUnits s)
      | none => .error (.invalidUtf8 .text5 orig)
  | acc, 0x22 :: rest => do
    let pref ←
      if acc.isEmpty then .ok []
      else match String.fromUTF8? (Bytes.ofList acc.reverse).data with
        | some s => .ok (Silmaril.Formats.Json.stringUnits s)
        | none => .error (.invalidUtf8 .text5 orig)
    let tailUnits ← decodeText5UnitsAux orig [] rest
    .ok (pref ++ [0x0022] ++ tailUnits)
  | acc, 0x5c :: rest => do
    let pref ←
      if acc.isEmpty then .ok []
      else match String.fromUTF8? (Bytes.ofList acc.reverse).data with
        | some s => .ok (Silmaril.Formats.Json.stringUnits s)
        | none => .error (.invalidUtf8 .text5 orig)
    match rest with
    | 0x22 :: tail => (pref ++ [0x0022] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x5c :: tail => (pref ++ [0x005c] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x2f :: tail => (pref ++ [0x002f] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x62 :: tail => (pref ++ [0x0008] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x66 :: tail => (pref ++ [0x000c] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x6e :: tail => (pref ++ [0x000a] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x72 :: tail => (pref ++ [0x000d] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x74 :: tail => (pref ++ [0x0009] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x27 :: tail => (pref ++ [0x0027] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x76 :: tail => (pref ++ [0x000b] ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x30 :: tail =>
      match tail with
      | d :: _ =>
        if isAsciiDigit d then .error (.invalidText5Escape orig)
        else (pref ++ [0x0000] ++ ·) <$> decodeText5UnitsAux orig [] tail
      | [] => .ok (pref ++ [0x0000])
    | 0x78 :: h0 :: h1 :: tail =>
      match hexDigitVal? h0, hexDigitVal? h1 with
      | some d0, some d1 =>
        (pref ++ [UInt16.ofNat (d0 * 16 + d1)] ++ ·) <$> decodeText5UnitsAux orig [] tail
      | _, _ => .error (.invalidText5Escape orig)
    | 0x75 :: h0 :: h1 :: h2 :: h3 :: tail =>
      match decodeHex4? h0 h1 h2 h3 with
      | some u => (pref ++ [u] ++ ·) <$> decodeText5UnitsAux orig [] tail
      | none => .error (.invalidText5Escape orig)
    | 0x0a :: tail => (pref ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x0d :: 0x0a :: tail => (pref ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0x0d :: tail => (pref ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0xe2 :: 0x80 :: 0xa8 :: tail => (pref ++ ·) <$> decodeText5UnitsAux orig [] tail
    | 0xe2 :: 0x80 :: 0xa9 :: tail => (pref ++ ·) <$> decodeText5UnitsAux orig [] tail
    | _ => .error (.invalidText5Escape orig)
  | acc, b :: rest =>
    if isTextOkByte b then
      decodeText5UnitsAux orig (b :: acc) rest
    else if b.toNat ≤ 0x1f then do
      let pref ←
        if acc.isEmpty then .ok []
        else match String.fromUTF8? (Bytes.ofList acc.reverse).data with
          | some s => .ok (Silmaril.Formats.Json.stringUnits s)
          | none => .error (.invalidUtf8 .text5 orig)
      let tailUnits ← decodeText5UnitsAux orig [] rest
      .ok (pref ++ [UInt16.ofNat b.toNat] ++ tailUnits)
    else
      .error (.invalidText5Escape orig)

/-- Decode a `JSONB_TEXT5` payload into UTF-16 `Json.Units`. -/
def decodeText5Units (payload : Bytes) : Except NormalizeError Units :=
  decodeText5UnitsAux payload [] payload.toList

/-- Text decoder extending `Json.textToUnits?` with `JSONB_TEXT5` normalization. -/
def textToUnitsJson5 (kind : TextKind) (payload : Bytes) : Except NormalizeError Units :=
  match kind with
  | .text =>
    if validTextPayload payload.toList then
      match String.fromUTF8? payload.data with
      | some s => .ok (Silmaril.Formats.Json.stringUnits s)
      | none => .error (.invalidUtf8 .text payload)
    else .error (.invalidTextPayload .text payload)
  | .textJ =>
    match decodeTextJUnitsAux [] payload.toList with
    | some u => .ok u
    | none => .error (.invalidTextPayload .textJ payload)
  | .textRaw =>
    match String.fromUTF8? payload.data with
    | some s => .ok (Silmaril.Formats.Json.stringUnits s)
    | none => .error (.invalidUtf8 .textRaw payload)
  | .text5 => decodeText5Units payload

mutual
  /-- Feature-gated JSON5-to-RFC normalization projection `Node → Except NormalizeError Tree.Rfc`.
  Conservatively extends `Silmaril.Formats.Sqlite.Jsonb.Json.toJsonTree?` on all
  RFC-compatible nodes while preserving object member order and duplicate keys. -/
  def toJsonTreeJson5 : Node → Except NormalizeError Tree.Rfc
    | .null => .ok .null
    | .bool b => .ok (.bool b)
    | .int p =>
      match parseIntDecimal? p with
      | some d => .ok (Tree.number d)
      | none => .error (.invalidIntPayload p)
    | .int5 p => Tree.number <$> parseInt5Decimal p
    | .float p =>
      match parseFloatDecimal? p with
      | some d => .ok (Tree.number d)
      | none => .error (.invalidFloatPayload p)
    | .float5 p => Tree.number <$> parseFloat5Decimal p
    | .text kind p => Tree.string <$> textToUnitsJson5 kind p
    | .array items => .array <$> toJsonTreeJson5List items
    | .object members => .object <$> toJsonTreeJson5Members members

  def toJsonTreeJson5List : List Node → Except NormalizeError (List Tree.Rfc)
    | [] => .ok []
    | x :: xs => do
      let t ← toJsonTreeJson5 x
      let ts ← toJsonTreeJson5List xs
      .ok (t :: ts)

  def toJsonTreeJson5Members : List (Key × Node) → Except NormalizeError (List (Units × Tree.Rfc))
    | [] => .ok []
    | (k, v) :: xs => do
      let ku ← textToUnitsJson5 k.kind k.payload
      let vt ← toJsonTreeJson5 v
      let rest ← toJsonTreeJson5Members xs
      .ok ((ku, vt) :: rest)
end

/-- Option-returning JSON5-normalizing projection. -/
def toJsonTreeJson5? (node : Node) : Option Tree.Rfc :=
  (toJsonTreeJson5 node).toOption

/-- Feature-gated projection selecting strict RFC vs JSON5-to-RFC normalization. -/
def toJsonTreeWith? (mode : ProjectionMode) (node : Node) : Option Tree.Rfc :=
  match mode with
  | .strictRfc => toJsonTree? node
  | .normalizeJson5 => toJsonTreeJson5? node

end Silmaril.Formats.Sqlite.Jsonb.Json5
