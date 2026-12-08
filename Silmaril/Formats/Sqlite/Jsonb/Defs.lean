module

public import Silmaril.Formats.Bytes

/-! # SQLite JSONB binary format: definitions and codec seam

Models SQLite 3.54.1 JSONB (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`,
SHA-256 `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52`).
See `Silmaril/Formats/Sqlite/Jsonb/README.md` for the source map, declared vs
observed quirks, validity levels, and scope boundaries.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Jsonb

/-- Maximum nesting depth enforced by SQLite (`JSON_MAX_DEPTH` in `sqlite3.c`). -/
def maxDepth : Nat := 1000

/-- Maximum payload size accepted by SQLite 3.54.1 (`u32` in `jsonbPayloadSizeWide`). -/
def maxPayloadSize : Nat := 4294967295

/-- The 13 defined JSONB element type tags (codes `0..12`; `13..15` are reserved). -/
inductive Tag where
  | null
  | true
  | false
  | int
  | int5
  | float
  | float5
  | text
  | textJ
  | text5
  | textRaw
  | array
  | object
  deriving DecidableEq, Repr

namespace Tag

/-- Wire type code in the lower 4 bits of the first header byte (`0..12`). -/
def code : Tag → Nat
  | .null => 0
  | .true => 1
  | .false => 2
  | .int => 3
  | .int5 => 4
  | .float => 5
  | .float5 => 6
  | .text => 7
  | .textJ => 8
  | .text5 => 9
  | .textRaw => 10
  | .array => 11
  | .object => 12

/-- Decode a lower-nibble type code; codes `13..15` (and `≥ 16`) are reserved/invalid. -/
def ofCode? : Nat → Option Tag
  | 0 => some .null
  | 1 => some .true
  | 2 => some .false
  | 3 => some .int
  | 4 => some .int5
  | 5 => some .float
  | 6 => some .float5
  | 7 => some .text
  | 8 => some .textJ
  | 9 => some .text5
  | 10 => some .textRaw
  | 11 => some .array
  | 12 => some .object
  | _ => none

/-- Atomic zero-payload tags (`NULL`, `TRUE`, `FALSE`). -/
def isAtomic : Tag → Bool
  | .null | .true | .false => Bool.true
  | _ => Bool.false

/-- Tags permitted as `JSONB_OBJECT` keys (`TEXT`, `TEXTJ`, `TEXT5`, `TEXTRAW`). -/
def isTextKey : Tag → Bool
  | .text | .textJ | .text5 | .textRaw => Bool.true
  | _ => Bool.false

/-- Container tags (`ARRAY`, `OBJECT`). -/
def isContainer : Tag → Bool
  | .array | .object => Bool.true
  | _ => Bool.false

end Tag

/-- The four JSONB text sub-tags permitted for strings and object keys. -/
inductive TextKind where
  | text
  | textJ
  | text5
  | textRaw
  deriving DecidableEq, Repr

namespace TextKind

def toTag : TextKind → Tag
  | .text => .text
  | .textJ => .textJ
  | .text5 => .text5
  | .textRaw => .textRaw

def ofTag? : Tag → Option TextKind
  | .text => some .text
  | .textJ => some .textJ
  | .text5 => some .text5
  | .textRaw => some .textRaw
  | _ => none

end TextKind

/-- Payload-size header encoding form determined by the upper 4 bits (`X >> 4`). -/
inductive SizeForm where
  /-- Inline size in the upper nibble (`0..11`), 1-byte total header. -/
  | inline (size : Nat)
  /-- 1-byte unsigned big-endian size (`X >> 4 = 12`), 2-byte total header. -/
  | u8
  /-- 2-byte unsigned big-endian size (`X >> 4 = 13`), 3-byte total header. -/
  | u16
  /-- 4-byte unsigned big-endian size (`X >> 4 = 14`), 5-byte total header. -/
  | u32
  /-- 8-byte unsigned big-endian size (`X >> 4 = 15`), 9-byte total header. -/
  | u64
  deriving DecidableEq, Repr

namespace SizeForm

/-- Upper nibble (`0..15`) written into the first header byte. -/
def highNibble : SizeForm → Nat
  | .inline n => n
  | .u8 => 12
  | .u16 => 13
  | .u32 => 14
  | .u64 => 15

/-- Number of extra big-endian payload-size bytes following the first header byte. -/
def extraBytes : SizeForm → Nat
  | .inline _ => 0
  | .u8 => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

/-- Total header length in bytes (`1`, `2`, `3`, `5`, or `9`). -/
def headerLen (form : SizeForm) : Nat := 1 + form.extraBytes

/-- Whether `size` is representable by `form` under the declared JSONB specification. -/
def fits (form : SizeForm) (size : Nat) : Bool :=
  match form with
  | .inline n => decide (n ≤ 11 ∧ size = n)
  | .u8 => decide (size < 2 ^ 8)
  | .u16 => decide (size < 2 ^ 16)
  | .u32 => decide (size < 2 ^ 32)
  | .u64 => decide (size < 2 ^ 64)

/-- Whether `size` is representable by `form` under SQLite 3.54.1
(`jsonbPayloadSizeWide` requires upper 4 bytes of `u64` to be zero, capping at `2^32 - 1`). -/
def fitsSqlite3541 (form : SizeForm) (size : Nat) : Bool :=
  match form with
  | .inline n => decide (n ≤ 11 ∧ size = n)
  | .u8 => decide (size < 2 ^ 8)
  | .u16 => decide (size < 2 ^ 16)
  | .u32 => decide (size < 2 ^ 32)
  | .u64 => decide (size < 2 ^ 32)

/-- The unique minimal (canonical) payload-size form for `size`. -/
def canonical (size : Nat) : SizeForm :=
  if size ≤ 11 then .inline size
  else if size < 2 ^ 8 then .u8
  else if size < 2 ^ 16 then .u16
  else if size < 2 ^ 32 then .u32
  else .u64

/-- Whether `form` is the canonical (minimal) form for `size`. -/
def isCanonical (form : SizeForm) (size : Nat) : Bool :=
  decide (form = canonical size)

end SizeForm

/-- Decoded JSONB element header (element tag, size form, and payload byte length). -/
structure Header where
  tag : Tag
  sizeForm : SizeForm
  payloadSize : Nat
  deriving DecidableEq, Repr

/-- Big-endian encoding of `n` in `width` bytes. -/
def encodeBE (width : Nat) (n : Nat) : List UInt8 :=
  match width with
  | 0 => []
  | w + 1 => encodeBE w (n / 256) ++ [UInt8.ofNat (n % 256)]

/-- Big-endian decoding of a byte list. -/
def decodeBE : List UInt8 → Nat
  | bs => bs.foldl (fun acc b => acc * 256 + b.toNat) 0

namespace Header

/-- Construct the canonical (minimal) header for `tag` and `payloadSize`. -/
def canonical (tag : Tag) (payloadSize : Nat) : Header :=
  ⟨tag, SizeForm.canonical payloadSize, payloadSize⟩

/-- Total header size in bytes. -/
def headerLen (h : Header) : Nat := h.sizeForm.headerLen

/-- Whether `h` uses the minimal payload-size form for `h.payloadSize`. -/
def isCanonical (h : Header) : Bool := h.sizeForm.isCanonical h.payloadSize

/-- Whether `h.payloadSize` fits in `h.sizeForm` under SQLite 3.54.1. -/
def fitsSqlite3541 (h : Header) : Bool := h.sizeForm.fitsSqlite3541 h.payloadSize

/-- Encode a header to bytes. Assumes `h.sizeForm.fits h.payloadSize`. -/
def encodeList (h : Header) : List UInt8 :=
  let first := UInt8.ofNat (h.sizeForm.highNibble * 16 + h.tag.code)
  first :: encodeBE h.sizeForm.extraBytes h.payloadSize

/-- Encode a header as `Bytes`. -/
def encode (h : Header) : Bytes := Bytes.ofList h.encodeList

end Header

/-- Classification of malformed JSONB inputs returned by the checked decoder. -/
inductive DecodeError where
  | emptyInput
  | reservedTag (code : Nat) (offset : Nat)
  | truncatedHeader (offset : Nat)
  | payloadSizeOverflow (offset : Nat)
  | truncatedPayload (offset : Nat) (expected : Nat) (available : Nat)
  | trailingBytes (consumed : Nat) (total : Nat)
  | nonCanonicalHeader (offset : Nat) (form : SizeForm) (payloadSize : Nat)
  | invalidAtomicHeader (tag : Tag) (headerLen : Nat) (payloadSize : Nat) (offset : Nat)
  | invalidPayload (tag : Tag) (offset : Nat)
  | nonTextObjectKey (tag : Tag) (offset : Nat)
  | oddObjectElements (offset : Nat)
  | maxDepthExceeded (offset : Nat) (limit : Nat)
  deriving DecidableEq, Repr

/-- Upstream SQLite `json_valid(X, flags)` levels and our strict-canonical level. -/
inductive ValidityLevel where
  /-- `json_valid(X, 4)` (`jsonArgIsJsonb`): top-level framing + short-text disambiguation. -/
  | superficial
  /-- `json_valid(X, 8)` (`jsonbValidityCheck`): full recursive validation up to `maxDepth`. -/
  | strict (depthLimit : Nat := maxDepth)
  /-- Strict validation plus canonical (minimal) payload-size header on every element. -/
  | strictCanonical (depthLimit : Nat := maxDepth)
  deriving DecidableEq, Repr

/-- Decode a JSONB header from the front of `bytes` (reporting `offset` in errors).
Matches `jsonbPayloadSize` / `jsonbPayloadSizeWide` in SQLite 3.54.1. -/
def Header.decodePrefix (offset : Nat) (bytes : List UInt8) :
    Except DecodeError (Header × List UInt8) :=
  match bytes with
  | [] => .error .emptyInput
  | first :: rest =>
    let tagCode := first.toNat % 16
    let hi := first.toNat / 16
    match Tag.ofCode? tagCode with
    | none => .error (.reservedTag tagCode offset)
    | some tag =>
      if hi ≤ 11 then
        .ok (⟨tag, .inline hi, hi⟩, rest)
      else if hi = 12 then
        match rest with
        | b0 :: tail => .ok (⟨tag, .u8, b0.toNat⟩, tail)
        | _ => .error (.truncatedHeader offset)
      else if hi = 13 then
        match rest with
        | b0 :: b1 :: tail =>
          .ok (⟨tag, .u16, decodeBE [b0, b1]⟩, tail)
        | _ => .error (.truncatedHeader offset)
      else if hi = 14 then
        match rest with
        | b0 :: b1 :: b2 :: b3 :: tail =>
          .ok (⟨tag, .u32, decodeBE [b0, b1, b2, b3]⟩, tail)
        | _ => .error (.truncatedHeader offset)
      else
        match rest with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail =>
          if b0 == 0 && b1 == 0 && b2 == 0 && b3 == 0 then
            .ok (⟨tag, .u64, decodeBE [b4, b5, b6, b7]⟩, tail)
          else
            .error (.payloadSizeOverflow offset)
        | _ => .error (.truncatedHeader offset)

/-- Decode a header at `offset` within `bytes`, returning `(header, payloadOffset)`. -/
def Header.decodeAt (bytes : Bytes) (offset : Nat) : Except DecodeError (Header × Nat) :=
  if offset ≥ bytes.length then
    .error (if bytes.length == 0 && offset == 0 then .emptyInput else .truncatedHeader offset)
  else
    match Header.decodePrefix offset (bytes.toList.drop offset) with
    | .ok (h, _) => .ok (h, offset + h.headerLen)
    | .error e => .error e

/-! ## Payload syntax validators matching `jsonbValidityCheck` (SQLite 3.54.1) -/

def isAsciiDigit (b : UInt8) : Bool := 0x30 ≤ b.toNat && b.toNat ≤ 0x39

def isAsciiHexDigit (b : UInt8) : Bool :=
  isAsciiDigit b ||
  (0x41 ≤ b.toNat && b.toNat ≤ 0x46) ||
  (0x61 ≤ b.toNat && b.toNat ≤ 0x66)

/-- Matches `jsonIsOk[b] || b == '\''` in SQLite 3.54.1 (`SQLITE_ASCII`). -/
def isTextOkByte (b : UInt8) : Bool :=
  0x20 ≤ b.toNat && b.toNat ≠ 0x22 && b.toNat ≠ 0x5c

/-- `JSONB_INT`: optional `'-'` followed by one or more ASCII digits.
Note: matches SQLite 3.54.1 `jsonbValidityCheck`, which does not forbid leading zeros. -/
def validIntPayload (bs : List UInt8) : Bool :=
  let digits := match bs with
    | 0x2d :: rest => rest
    | _ => bs
  !digits.isEmpty && digits.all isAsciiDigit

/-- `JSONB_INT5`: optional `'-'`, `"0x"` or `"0X"`, followed by one or more hex digits. -/
def validInt5Payload (bs : List UInt8) : Bool :=
  let body := match bs with
    | 0x2d :: rest => rest
    | _ => bs
  match body with
  | 0x30 :: x :: rest =>
    (x == 0x78 || x == 0x58) && !rest.isEmpty && rest.all isAsciiHexDigit
  | _ => false

/-- Helper loop for `JSONB_FLOAT` / `JSONB_FLOAT5` matching lines 215224–215247 of `sqlite3.c`.
`seen`: `0` = initial, `1` = `'.'` seen, `2` = `'e'`/`'E'` seen. -/
def validFloatLoop (strictFloat : Bool) (seen : Nat) (bs : List UInt8) : Bool :=
  match bs with
  | [] => seen > 0
  | b :: rest =>
    if isAsciiDigit b then
      validFloatLoop strictFloat seen rest
    else if b == 0x2e then
      if seen > 0 then false
      else if strictFloat then
        match rest with
        | c :: tail => isAsciiDigit c && validFloatLoop strictFloat 1 tail
        | [] => false
      else
        validFloatLoop strictFloat 1 rest
    else if b == 0x65 || b == 0x45 then
      if seen == 2 then false
      else match rest with
        | [] => false
        | c :: rest' =>
          if c == 0x2b || c == 0x2d then
            !rest'.isEmpty && validFloatLoop strictFloat 2 rest'
          else
            isAsciiDigit c && validFloatLoop strictFloat 2 rest'
    else
      false
termination_by bs.length

/-- `JSONB_FLOAT` / `JSONB_FLOAT5` payload validator matching lines 215204–215248 of `sqlite3.c`. -/
def validFloatPayload (strictFloat : Bool) (bs : List UInt8) : Bool :=
  if bs.length < 2 then false
  else
    let (body, minOk) := match bs with
      | 0x2d :: rest => (rest, decide (bs.length ≥ 3))
      | _ => (bs, true)
    if !minOk then false
    else match body with
      | 0x2e :: rest =>
        if strictFloat then false
        else match rest with
          | c :: tail => isAsciiDigit c && validFloatLoop strictFloat 1 tail
          | [] => false
      | 0x30 :: rest =>
        if strictFloat then
          match rest with
          | c :: _ :: _ =>
            (c == 0x2e || c == 0x65 || c == 0x45) && validFloatLoop strictFloat 0 rest
          | _ => false
        else
          validFloatLoop strictFloat 0 rest
      | _ => validFloatLoop strictFloat 0 body

/-- `JSONB_TEXT` payload validator matching lines 215249–215257 of `sqlite3.c`. -/
def validTextPayload (bs : List UInt8) : Bool :=
  bs.all isTextOkByte

/-- Simple JSON escape character after `\` (`"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`). -/
def isJsonSimpleEscape (b : UInt8) : Bool :=
  b == 0x22 || b == 0x5c || b == 0x2f || b == 0x62 ||
  b == 0x66 || b == 0x6e || b == 0x72 || b == 0x74

/-- `JSONB_TEXTJ` payload validator matching lines 215258–215288 of `sqlite3.c` for `x == JSONB_TEXTJ`. -/
def validTextJPayload : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if isTextOkByte b then validTextJPayload rest
    else if b == 0x5c then
      match rest with
      | c :: tail =>
        if isJsonSimpleEscape c then validTextJPayload tail
        else if c == 0x75 then
          match tail with
          | h0 :: h1 :: h2 :: h3 :: tail' =>
            isAsciiHexDigit h0 && isAsciiHexDigit h1 &&
            isAsciiHexDigit h2 && isAsciiHexDigit h3 &&
            validTextJPayload tail'
          | _ => false
        else false
      | [] => false
    else false

/-- Skip JSON5 line continuations (`\\\n`, `\\\r`, `\\\r\n`, `\\\u2028`, `\\\u2029`),
matching `jsonBytesToBypass` (lines 216634–216660 of `sqlite3.c`). -/
def bypassLineContinuations : List UInt8 → Nat × List UInt8
  | 0x5c :: 0x0a :: rest =>
    let (n, tail) := bypassLineContinuations rest
    (n + 2, tail)
  | 0x5c :: 0x0d :: 0x0a :: rest =>
    let (n, tail) := bypassLineContinuations rest
    (n + 3, tail)
  | 0x5c :: 0x0d :: rest =>
    let (n, tail) := bypassLineContinuations rest
    (n + 2, tail)
  | 0x5c :: 0xe2 :: 0x80 :: 0xa8 :: rest =>
    let (n, tail) := bypassLineContinuations rest
    (n + 4, tail)
  | 0x5c :: 0xe2 :: 0x80 :: 0xa9 :: rest =>
    let (n, tail) := bypassLineContinuations rest
    (n + 4, tail)
  | bs => (0, bs)

/-- Advance one UTF-8 character as `sqlite3Utf8ReadLimited` does after a line continuation. -/
def skipUtf8Limited : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if b.toNat < 0xc0 then rest
    else rest.dropWhile (fun c => (c.toNat &&& 0xc0) == 0x80)

/-- Consume one JSON5 escape starting at `\` (already matched), matching
`jsonUnescapeOneChar` (lines 216672–216755 of `sqlite3.c`).
Returns `some remaining` on valid escape, `none` on `JSON_INVALID_CHAR`. -/
def consumeText5Escape : Nat → List UInt8 → Option (List UInt8)
  | 0, _ => none
  | fuel + 1, rest =>
    match rest with
    | [] => none
    | c :: tail =>
      if isJsonSimpleEscape c || c == 0x27 || c == 0x76 then
        some tail
      else if c == 0x30 then
        -- Stock 3.54.1 rejects \0 followed by an ASCII digit
        match tail with
        | d :: _ => if isAsciiDigit d then none else some tail
        | [] => some []
      else if c == 0x75 then
        match tail with
        | h0 :: h1 :: h2 :: h3 :: tail' =>
          if isAsciiHexDigit h0 && isAsciiHexDigit h1 &&
             isAsciiHexDigit h2 && isAsciiHexDigit h3 then some tail'
          else none
        | _ => none
      else if c == 0x78 then
        -- Observed SQLite 3.54.1 quirk: checks 2 bytes remain, does not check hex digits
        match tail with
        | _ :: _ :: tail' => some tail'
        | _ => none
      else if c == 0x0a || c == 0x0d || c == 0xe2 then
        let (nSkip, after) := bypassLineContinuations (0x5c :: c :: tail)
        if nSkip == 0 then none
        else match after with
          | [] => some []
          | 0x5c :: after' => consumeText5Escape fuel after'
          | _ => some (skipUtf8Limited after)
      else
        none

/-- `JSONB_TEXT5` payload validator matching lines 215258–215288 of `sqlite3.c`. -/
def validText5PayloadAux : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, b :: rest =>
    if isTextOkByte b || b == 0x22 || b.toNat ≤ 0x1f then
      validText5PayloadAux fuel rest
    else if b == 0x5c then
      match rest with
      | c :: tail =>
        if isJsonSimpleEscape c then validText5PayloadAux fuel tail
        else if c == 0x75 then
          match tail with
          | h0 :: h1 :: h2 :: h3 :: tail' =>
            isAsciiHexDigit h0 && isAsciiHexDigit h1 &&
            isAsciiHexDigit h2 && isAsciiHexDigit h3 &&
            validText5PayloadAux fuel tail'
          | _ => false
        else
          match consumeText5Escape (fuel + 1) rest with
          | some tail' => validText5PayloadAux fuel tail'
          | none => false
      | [] => false
    else false

def validText5Payload (bs : List UInt8) : Bool :=
  validText5PayloadAux bs.length bs

/-- Payload syntax validation for scalar tags, matching `jsonbValidityCheck`. -/
def validScalarPayload (tag : Tag) (bs : List UInt8) : Bool :=
  match tag with
  | .null | .true | .false => bs.isEmpty
  | .int => validIntPayload bs
  | .int5 => validInt5Payload bs
  | .float => validFloatPayload true bs
  | .float5 => validFloatPayload false bs
  | .text => validTextPayload bs
  | .textJ => validTextJPayload bs
  | .text5 => validText5Payload bs
  | .textRaw => true
  | .array | .object => true

/-! ## Faithful JSONB AST (`Node`) and codec seam -/

/-- A JSONB object member key, preserving its exact text sub-tag and raw payload bytes. -/
structure Key where
  kind : TextKind
  payload : Bytes
  deriving DecidableEq

/-- Faithful SQLite JSONB value tree.
Preserves exact scalar tags (`int` vs `int5`, `float` vs `float5`, `text`/`textJ`/`text5`/`textRaw`),
raw scalar payload bytes, array element order, and object member order + duplicate keys. -/
inductive Node where
  | null
  | bool (value : Bool)
  | int (payload : Bytes)
  | int5 (payload : Bytes)
  | float (payload : Bytes)
  | float5 (payload : Bytes)
  | text (kind : TextKind) (payload : Bytes)
  | array (items : List Node)
  | object (members : List (Key × Node))

namespace Node

mutual
  def decEq (a b : Node) : Decidable (a = b) :=
    match a, b with
    | .null, .null => isTrue rfl
    | .bool x, .bool y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.bool.inj heq))
    | .int x, .int y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.int.inj heq))
    | .int5 x, .int5 y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.int5.inj heq))
    | .float x, .float y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.float.inj heq))
    | .float5 x, .float5 y =>
      match inferInstanceAs (Decidable (x = y)) with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.float5.inj heq))
    | .text kx px, .text ky py =>
      match inferInstanceAs (Decidable (kx = ky)), inferInstanceAs (Decidable (px = py)) with
      | isTrue hk, isTrue hp => isTrue (by subst hk; subst hp; rfl)
      | isFalse hk, _ => isFalse (fun heq => hk (Node.text.inj heq).1)
      | _, isFalse hp => isFalse (fun heq => hp (Node.text.inj heq).2)
    | .array xs, .array ys =>
      match decEqList xs ys with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.array.inj heq))
    | .object xs, .object ys =>
      match decEqMembers xs ys with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun heq => h (Node.object.inj heq))
    | .null, .bool _ | .null, .int _ | .null, .int5 _ | .null, .float _ | .null, .float5 _
    | .null, .text _ _ | .null, .array _ | .null, .object _
    | .bool _, .null | .bool _, .int _ | .bool _, .int5 _ | .bool _, .float _ | .bool _, .float5 _
    | .bool _, .text _ _ | .bool _, .array _ | .bool _, .object _
    | .int _, .null | .int _, .bool _ | .int _, .int5 _ | .int _, .float _ | .int _, .float5 _
    | .int _, .text _ _ | .int _, .array _ | .int _, .object _
    | .int5 _, .null | .int5 _, .bool _ | .int5 _, .int _ | .int5 _, .float _ | .int5 _, .float5 _
    | .int5 _, .text _ _ | .int5 _, .array _ | .int5 _, .object _
    | .float _, .null | .float _, .bool _ | .float _, .int _ | .float _, .int5 _ | .float _, .float5 _
    | .float _, .text _ _ | .float _, .array _ | .float _, .object _
    | .float5 _, .null | .float5 _, .bool _ | .float5 _, .int _ | .float5 _, .int5 _ | .float5 _, .float _
    | .float5 _, .text _ _ | .float5 _, .array _ | .float5 _, .object _
    | .text _ _, .null | .text _ _, .bool _ | .text _ _, .int _ | .text _ _, .int5 _
    | .text _ _, .float _ | .text _ _, .float5 _ | .text _ _, .array _ | .text _ _, .object _
    | .array _, .null | .array _, .bool _ | .array _, .int _ | .array _, .int5 _
    | .array _, .float _ | .array _, .float5 _ | .array _, .text _ _ | .array _, .object _
    | .object _, .null | .object _, .bool _ | .object _, .int _ | .object _, .int5 _
    | .object _, .float _ | .object _, .float5 _ | .object _, .text _ _ | .object _, .array _ =>
      isFalse (by intro h; cases h)

  def decEqList (xs ys : List Node) : Decidable (xs = ys) :=
    match xs, ys with
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs', y :: ys' =>
      match decEq x y, decEqList xs' ys' with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h1, _ => isFalse (fun h => h1 (List.cons.inj h).1)
      | _, isFalse h2 => isFalse (fun h => h2 (List.cons.inj h).2)

  def decEqMembers (xs ys : List (Key × Node)) : Decidable (xs = ys) :=
    match xs, ys with
    | [], [] => isTrue rfl
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
    | (kx, vx) :: xs', (ky, vy) :: ys' =>
      match inferInstanceAs (Decidable (kx = ky)), decEq vx vy, decEqMembers xs' ys' with
      | isTrue hk, isTrue hv, isTrue ht => isTrue (by subst hk; subst hv; subst ht; rfl)
      | isFalse hk, _, _ => isFalse (fun h => hk (Prod.mk.inj (List.cons.inj h).1).1)
      | _, isFalse hv, _ => isFalse (fun h => hv (Prod.mk.inj (List.cons.inj h).1).2)
      | _, _, isFalse ht => isFalse (fun h => ht (List.cons.inj h).2)
end

instance : DecidableEq Node := decEq

/-- The JSONB element tag of `node`. -/
def tag : Node → Tag
  | .null => .null
  | .bool true => .true
  | .bool false => .false
  | .int _ => .int
  | .int5 _ => .int5
  | .float _ => .float
  | .float5 _ => .float5
  | .text kind _ => kind.toTag
  | .array _ => .array
  | .object _ => .object

mutual
  /-- Nesting depth of `node` (scalars have depth 1; empty containers have depth 1;
  non-empty containers have depth `1 + max child depth`), matching `jsonValidFunc`
  calling `jsonbValidityCheck(..., iDepth = 1)`. -/
  def depth : Node → Nat
    | .null | .bool _ | .int _ | .int5 _ | .float _ | .float5 _ | .text _ _ => 1
    | .array items => 1 + listDepth items
    | .object members => 1 + membersDepth members

  def listDepth : List Node → Nat
    | [] => 0
    | x :: xs => max (depth x) (listDepth xs)

  def membersDepth : List (Key × Node) → Nat
    | [] => 0
    | (_, v) :: xs => max (max 1 (depth v)) (membersDepth xs)
end

mutual
  /-- Canonical JSONB byte encoding (every element uses `Header.canonical`). -/
  def encodeList : Node → List UInt8
    | .null => [0x00]
    | .bool true => [0x01]
    | .bool false => [0x02]
    | .int p => (Header.canonical .int p.length).encodeList ++ p.toList
    | .int5 p => (Header.canonical .int5 p.length).encodeList ++ p.toList
    | .float p => (Header.canonical .float p.length).encodeList ++ p.toList
    | .float5 p => (Header.canonical .float5 p.length).encodeList ++ p.toList
    | .text kind p => (Header.canonical kind.toTag p.length).encodeList ++ p.toList
    | .array items =>
      let payload := encodeArrayItems items
      (Header.canonical .array payload.length).encodeList ++ payload
    | .object members =>
      let payload := encodeObjectMembers members
      (Header.canonical .object payload.length).encodeList ++ payload

  def encodeArrayItems : List Node → List UInt8
    | [] => []
    | x :: xs => encodeList x ++ encodeArrayItems xs

  def encodeObjectMembers : List (Key × Node) → List UInt8
    | [] => []
    | (k, v) :: xs =>
      (Header.canonical k.kind.toTag k.payload.length).encodeList ++
        k.payload.toList ++ encodeList v ++ encodeObjectMembers xs
end

/-- Encode a `Node` to its canonical SQLite JSONB byte representation. -/
def encode (node : Node) : Bytes := Bytes.ofList node.encodeList

mutual
  /-- Well-formedness predicate characterizing the checked decoder's (`decodeWith`)
  accepted domain at nesting depth `depth` under `depthLimit`: every scalar payload
  satisfies our `validScalarPayload` model of SQLite 3.54.1's `jsonbValidityCheck`,
  every payload byte length fits in `u32` (`< 2^32`), and every node (including
  object keys) has depth `≤ depthLimit`. -/
  def WellFormedAt (depth depthLimit : Nat) : Node → Prop
    | .null => depth ≤ depthLimit
    | .bool _ => depth ≤ depthLimit
    | .int p => depth ≤ depthLimit ∧ validIntPayload p.toList = true ∧ p.length < 2 ^ 32
    | .int5 p => depth ≤ depthLimit ∧ validInt5Payload p.toList = true ∧ p.length < 2 ^ 32
    | .float p => depth ≤ depthLimit ∧ validFloatPayload true p.toList = true ∧ p.length < 2 ^ 32
    | .float5 p => depth ≤ depthLimit ∧ validFloatPayload false p.toList = true ∧ p.length < 2 ^ 32
    | .text kind p =>
      depth ≤ depthLimit ∧ validScalarPayload kind.toTag p.toList = true ∧ p.length < 2 ^ 32
    | .array items =>
      depth ≤ depthLimit ∧ (encodeArrayItems items).length < 2 ^ 32 ∧
        WellFormedListAt (depth + 1) depthLimit items
    | .object members =>
      depth ≤ depthLimit ∧ (encodeObjectMembers members).length < 2 ^ 32 ∧
        WellFormedMembersAt (depth + 1) depthLimit members

  def WellFormedListAt (depth depthLimit : Nat) : List Node → Prop
    | [] => True
    | x :: xs => WellFormedAt depth depthLimit x ∧ WellFormedListAt depth depthLimit xs

  def WellFormedMembersAt (depth depthLimit : Nat) : List (Key × Node) → Prop
    | [] => True
    | (k, v) :: xs =>
      depth ≤ depthLimit ∧
      validScalarPayload k.kind.toTag k.payload.toList = true ∧
      k.payload.length < 2 ^ 32 ∧
      WellFormedAt depth depthLimit v ∧
      WellFormedMembersAt depth depthLimit xs
end

/-- Well-formedness of a top-level `Node` under `depthLimit` (default `maxDepth = 1000`). -/
def WellFormed (depthLimit : Nat := maxDepth) (node : Node) : Prop :=
  WellFormedAt 1 depthLimit node

end Node

/-- Canonical JSONB encoding entry point. -/
def encode (node : Node) : Bytes := node.encode

/-! ## Checked recursive decoder (`decode`, `decodeCanonical`, `decode?`) -/

mutual
  /-- Decode one JSONB element from `bytes` (which must contain at least one element)
  at byte position `offset` and nesting depth `depth` (starting at 1), returning
  `(node, remainingBytes, nextOffset)`. -/
  def decodeOneAux (requireCanonical : Bool) (depthLimit : Nat) :
      Nat → Nat → Nat → List UInt8 → Except DecodeError (Node × List UInt8 × Nat)
    | 0, _, offset, _ => .error (.truncatedPayload offset 1 0)
    | fuel + 1, depth, offset, bytes =>
      if depth > depthLimit then
        .error (.maxDepthExceeded offset depthLimit)
      else
        match Header.decodePrefix offset bytes with
        | .error e => .error e
        | .ok (h, afterHeader) =>
          if requireCanonical && !h.isCanonical then
            .error (.nonCanonicalHeader offset h.sizeForm h.payloadSize)
          else if afterHeader.length < h.payloadSize then
            .error (.truncatedPayload offset h.payloadSize afterHeader.length)
          else
            let payload := afterHeader.take h.payloadSize
            let rest := afterHeader.drop h.payloadSize
            let nextOffset := offset + h.headerLen + h.payloadSize
            match h.tag with
            | .null =>
              if h.headerLen + h.payloadSize == 1 then .ok (.null, rest, nextOffset)
              else .error (.invalidAtomicHeader .null h.headerLen h.payloadSize offset)
            | .true =>
              if h.headerLen + h.payloadSize == 1 then .ok (.bool true, rest, nextOffset)
              else .error (.invalidAtomicHeader .true h.headerLen h.payloadSize offset)
            | .false =>
              if h.headerLen + h.payloadSize == 1 then .ok (.bool false, rest, nextOffset)
              else .error (.invalidAtomicHeader .false h.headerLen h.payloadSize offset)
            | .int =>
              if validIntPayload payload then .ok (.int (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .int offset)
            | .int5 =>
              if validInt5Payload payload then .ok (.int5 (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .int5 offset)
            | .float =>
              if validFloatPayload true payload then .ok (.float (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .float offset)
            | .float5 =>
              if validFloatPayload false payload then .ok (.float5 (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .float5 offset)
            | .text =>
              if validTextPayload payload then .ok (.text .text (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .text offset)
            | .textJ =>
              if validTextJPayload payload then .ok (.text .textJ (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .textJ offset)
            | .text5 =>
              if validText5Payload payload then .ok (.text .text5 (Bytes.ofList payload), rest, nextOffset)
              else .error (.invalidPayload .text5 offset)
            | .textRaw =>
              .ok (.text .textRaw (Bytes.ofList payload), rest, nextOffset)
            | .array =>
              match decodeArrayAux requireCanonical depthLimit fuel (depth + 1)
                      (offset + h.headerLen) payload with
              | .ok items => .ok (.array items, rest, nextOffset)
              | .error e => .error e
            | .object =>
              match decodeObjectAux requireCanonical depthLimit fuel (depth + 1)
                      (offset + h.headerLen) payload with
              | .ok members => .ok (.object members, rest, nextOffset)
              | .error e => .error e

  def decodeArrayAux (requireCanonical : Bool) (depthLimit : Nat) :
      Nat → Nat → Nat → List UInt8 → Except DecodeError (List Node)
    | _, _, _, [] => .ok []
    | 0, _, offset, _ => .error (.truncatedPayload offset 1 0)
    | fuel + 1, depth, offset, bytes =>
      match decodeOneAux requireCanonical depthLimit fuel depth offset bytes with
      | .error e => .error e
      | .ok (item, rest, nextOffset) =>
        match decodeArrayAux requireCanonical depthLimit fuel depth nextOffset rest with
        | .error e => .error e
        | .ok items => .ok (item :: items)

  def decodeObjectAux (requireCanonical : Bool) (depthLimit : Nat) :
      Nat → Nat → Nat → List UInt8 → Except DecodeError (List (Key × Node))
    | _, _, _, [] => .ok []
    | 0, _, offset, _ => .error (.truncatedPayload offset 1 0)
    | fuel + 1, depth, offset, bytes =>
      match decodeOneAux requireCanonical depthLimit fuel depth offset bytes with
      | .error e => .error e
      | .ok (keyNode, afterKey, valOffset) =>
        match keyNode with
        | .text kind keyPayload =>
          match afterKey with
          | [] => .error (.oddObjectElements valOffset)
          | _ =>
            match decodeOneAux requireCanonical depthLimit fuel depth valOffset afterKey with
            | .error e => .error e
            | .ok (valNode, rest, nextOffset) =>
              match decodeObjectAux requireCanonical depthLimit fuel depth nextOffset rest with
              | .error e => .error e
              | .ok members => .ok ((⟨kind, keyPayload⟩, valNode) :: members)
        | other => .error (.nonTextObjectKey other.tag offset)
end

/-- Checked JSONB decoder parameterized by canonicality requirement and depth limit. -/
def decodeWith (requireCanonical : Bool) (depthLimit : Nat := maxDepth) (bytes : Bytes) :
    Except DecodeError Node :=
  let bs := bytes.toList
  match decodeOneAux requireCanonical depthLimit (2 * bs.length + 1) 1 0 bs with
  | .error e => .error e
  | .ok (node, rest, consumed) =>
    if rest.isEmpty then .ok node
    else .error (.trailingBytes consumed bs.length)

/-- Checked JSONB decoder matching SQLite 3.54.1 strict validity (`json_valid(X, 8)`).
Accepts non-minimal payload-size forms on tags `3..12`. -/
def decode (bytes : Bytes) : Except DecodeError Node :=
  decodeWith false maxDepth bytes

/-- Checked canonical JSONB decoder: requires minimal payload-size headers on every element. -/
def decodeCanonical (bytes : Bytes) : Except DecodeError Node :=
  decodeWith true maxDepth bytes

/-- Option-returning checked JSONB decoder. -/
def decode? (bytes : Bytes) : Option Node :=
  (decode bytes).toOption

/-! ## Upstream validity predicates (`json_valid(X, 4)` and `json_valid(X, 8)`) -/

/-- Strict validity check matching `json_valid(X, 8)` (`jsonbValidityCheck(..., 1)`). -/
def checkStrict (depthLimit : Nat := maxDepth) (bytes : Bytes) : Bool :=
  (decodeWith false depthLimit bytes).isOk

/-- Superficial validity check matching `json_valid(X, 4)` (`jsonArgIsJsonb`,
lines 217563–217582 of `sqlite3.c`), including the short-text disambiguation rule. -/
def checkSuperficial (bytes : Bytes) : Bool :=
  let bs := bytes.toList
  match bs with
  | [] => false
  | first :: _ =>
    match Header.decodePrefix 0 bs with
    | .error _ => false
    | .ok (h, afterHeader) =>
      if h.payloadSize != afterHeader.length then false
      else if h.tag.isAtomic && h.payloadSize != 0 then false
      else if h.payloadSize > 7 ||
              (first != 0x7b && first != 0x5b && !isAsciiDigit first) then
        true
      else
        checkStrict maxDepth bytes

/-- Check validity at an explicit `ValidityLevel`. -/
def checkValidity (level : ValidityLevel) (bytes : Bytes) : Bool :=
  match level with
  | .superficial => checkSuperficial bytes
  | .strict limit => checkStrict limit bytes
  | .strictCanonical limit => (decodeWith true limit bytes).isOk

end Silmaril.Formats.Sqlite.Jsonb
