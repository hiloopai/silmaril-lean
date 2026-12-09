module

public import Silmaril.Formats.Dasl.Star.Thms

/-!
# STAR fixtures

Hand-written positive and negative fixtures for `Star.parse?` and `Star.render?`, each checked by
`decide` (or `rfl`) in the kernel. Rejections name the expected `Error`, one rule at a time.
They follow the shapes of the interop vectors (`Interop`) and add rules those do not cover:
DRISL links, floats and UTF-8 in the metadata, rendering, and parser limits.

The first two rejections are vectors of the older set the specification links
(`microcosm.blue/star` branch `interop`, commit `3c761110b5868cde64b4e04ce8a122cf93226bed`),
whose framing has no control bytes.
-/

namespace Silmaril.Formats.Dasl.Star.Examples

open Silmaril.Formats.Dasl.Star

/-- The metadata encoding, the `$type` and the pairs of an accepted archive. -/
def accepted (bytes : Bytes) : Option (Bytes × Bytes × List Pair) :=
  match parse? bytes with
  | .ok archive => archive.type?.map fun type => (archive.metadata.encode, type, archive.pairs)
  | .error _ => none

/-- The error of a rejected archive. -/
def rejected (bytes : Bytes) : Option Error :=
  match parse? bytes with
  | .ok _ => none
  | .error error => some error

/-! ## Constants -/

example : magic = "*l".toUTF8.data.toList ++ [0x01, 0x00] := by decide
example : typeKey = [0x24, 0x74, 0x79, 0x70, 0x65] := by decide
example : mediaType = "application/vnd.dasl.star" := rfl
example : fileExtension = ".star" := rfl

/-! ## Metadata pieces -/

/-- `{"$type": ""}` -/
def emptyType : Bytes := [0xA1, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60]
/-- `{"$type": "abc"}` -/
def abcType : Bytes := [0xA1, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x63, 0x61, 0x62, 0x63]
/-- `{"$type": "abc", "banana": "loaf"}` -/
def bananaType : Bytes :=
  [0xA2, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x63, 0x61, 0x62, 0x63,
    0x66, 0x62, 0x61, 0x6E, 0x61, 0x6E, 0x61, 0x64, 0x6C, 0x6F, 0x61, 0x66]
/-- `{"arr": [], "$type": "abc"}`: keys sort by encoding, so the shorter `arr` comes first. -/
def arrType : Bytes :=
  [0xA2, 0x63, 0x61, 0x72, 0x72, 0x80, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x63, 0x61, 0x62, 0x63]
/-- `{"$type": "", "filler": "D" * 111}`: 128 bytes, so its length prefix is `80 01`. -/
def fillerType : Bytes :=
  [0xA2, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60, 0x66, 0x66, 0x69, 0x6C, 0x6C, 0x65, 0x72,
    0x78, 0x6F] ++ List.replicate 111 0x44
/-- A DASL CID: version 1, DRISL codec, SHA-256, 32 digest bytes. -/
def daslCid (codec : UInt8) : Bytes := [0x01, codec, 0x12, 0x20] ++ List.replicate 32 0xAB
/-- `{"l": CID, "$type": ""}` with the CID in tag 42 (`D8 2A`, a 37-byte string `00 ++ cid`). -/
def linkType (codec : UInt8) : Bytes :=
  [0xA2, 0x61, 0x6C, 0xD8, 0x2A, 0x58, 0x25, 0x00] ++ daslCid codec ++
    [0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60]
/-- `{"$type": "", "f": 1.5}`, a float DRISL allows. -/
def floatType (bits : Bytes) : Bytes :=
  [0xA2, 0x61, 0x66, 0xFB] ++ bits ++ [0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60]

example : fillerType.length = 128 := rfl
example : (linkType 0x71).length = 51 := by decide

/-! ## Accepted archives -/

-- Minimal: `{"$type": ""}`, no pairs.
example : accepted (magic ++ [0x08] ++ emptyType ++ [0x00]) = some (emptyType, [], []) := by
  decide
-- One pair with an empty key and an empty value.
example : accepted (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x00, 0x00]) =
    some (emptyType, [], [⟨[], []⟩]) := by decide
-- Duplicate (empty) keys are permitted.
example : accepted (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00]) =
    some (emptyType, [], [⟨[], []⟩, ⟨[], []⟩]) := by decide
-- A short non-empty `$type`.
example : accepted (magic ++ [0x0B] ++ abcType ++ [0x00]) =
    some (abcType, [0x61, 0x62, 0x63], []) := by decide
-- Other metadata keys are arbitrary DRISL.
example : accepted (magic ++ [0x17] ++ bananaType ++ [0x00]) =
    some (bananaType, [0x61, 0x62, 0x63], []) := by decide
example : accepted (magic ++ [0x10] ++ arrType ++ [0x01, 0x01, 0xAA, 0x01, 0xBB, 0x00]) =
    some (arrType, [0x61, 0x62, 0x63], [⟨[0xAA], [0xBB]⟩]) := by decide
-- A two-byte metadata length prefix.
set_option maxRecDepth 8192 in
example : accepted (magic ++ [0x80, 0x01] ++ fillerType ++ [0x00]) =
    some (fillerType, [], []) := by decide
-- An empty key with a `00` value, and a `00` key with an empty value.
example : accepted (magic ++ [0x0B] ++ abcType ++ [0x01, 0x00, 0x01, 0x00, 0x00]) =
    some (abcType, [0x61, 0x62, 0x63], [⟨[], [0x00]⟩]) := by decide
example : accepted (magic ++ [0x0B] ++ abcType ++ [0x01, 0x01, 0x00, 0x00, 0x00]) =
    some (abcType, [0x61, 0x62, 0x63], [⟨[0x00], []⟩]) := by decide
-- Two-byte key and value length prefixes.
set_option maxRecDepth 8192 in
example : accepted (magic ++ [0x08] ++ emptyType ++ [0x01, 0x80, 0x01] ++
    List.replicate 128 0x44 ++ [0x00, 0x00]) =
    some (emptyType, [], [⟨List.replicate 128 0x44, []⟩]) := by decide
set_option maxRecDepth 8192 in
example : accepted (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x80, 0x01] ++
    List.replicate 128 0x44 ++ [0x00]) =
    some (emptyType, [], [⟨[], List.replicate 128 0x44⟩]) := by decide
-- A few pairs.
example : accepted (magic ++ [0x0B] ++ abcType ++
    [0x01, 0x01, 0xAA, 0x01, 0xBB, 0x01, 0x02, 0xCC, 0xDD, 0x02, 0xEE, 0xFF, 0x00]) =
    some (abcType, [0x61, 0x62, 0x63], [⟨[0xAA], [0xBB]⟩, ⟨[0xCC, 0xDD], [0xEE, 0xFF]⟩]) := by
  decide
-- Order is kept, not sorted.
example : accepted (magic ++ [0x0B] ++ abcType ++
    [0x01, 0x01, 0xFF, 0x00, 0x01, 0x01, 0xAA, 0x00, 0x00]) =
    some (abcType, [0x61, 0x62, 0x63], [⟨[0xFF], []⟩, ⟨[0xAA], []⟩]) := by decide
-- A DASL CID link (tag 42) and a binary64 float in the metadata.
example : accepted (magic ++ [0x33] ++ linkType 0x71 ++ [0x00]) =
    some (linkType 0x71, [], []) := by decide
example : accepted (magic ++ [0x13] ++ floatType [0x3F, 0xF8, 0, 0, 0, 0, 0, 0] ++ [0x00]) =
    some (floatType [0x3F, 0xF8, 0, 0, 0, 0, 0, 0], [], []) := by decide

/-! ## Rejected archives: framing -/

-- The older interop set has no control bytes: its minimal archive lacks the `00` end, and its
-- one-empty-pair archive reads as an end byte followed by a trailing byte.
example : rejected (magic ++ [0x08] ++ emptyType) = some .missingEnd := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x00, 0x00]) = some .trailingBytes := by
  decide

example : rejected [] = some .badMagic := by decide
example : rejected ([0x08] ++ emptyType ++ [0x00]) = some .badMagic := by decide
example : rejected [0x2A, 0x6C, 0x01] = some .badMagic := by decide
example : rejected ([0x2A, 0x6C, 0x01, 0x01, 0x08] ++ emptyType ++ [0x00]) = some .badMagic := by
  decide
-- Magic only: the metadata is required.
example : rejected magic = some .badLength := by decide
-- Length prefixes: truncated, non-minimal, longer than nine bytes.
example : rejected (magic ++ [0x80]) = some .badLength := by decide
example : rejected (magic ++ [0x88, 0x00] ++ emptyType ++ [0x00]) = some .badLength := by decide
example : rejected (magic ++ [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01] ++
    emptyType ++ [0x00]) = some .badLength := by decide
-- A length beyond the input.
example : rejected (magic ++ [0x09] ++ emptyType) = some .truncated := by decide
-- Control bytes other than `01` and `00`, bytes after the end, and a missing end.
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x02]) = some (.badControl 0x02) := by
  decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x00, 0xFF]) = some .trailingBytes := by
  decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x00]) = some .missingEnd := by
  decide

/-! ## Rejected archives: metadata -/

-- Zero-length metadata.
example : rejected (magic ++ [0x00, 0x00]) = some .badMetadata := by decide
-- Not a map: the integer 1, an empty array.
example : rejected (magic ++ [0x01, 0x01, 0x00]) = some .missingType := by decide
example : rejected (magic ++ [0x01, 0x80, 0x00]) = some .missingType := by decide
-- A map without `$type`, and a `$type` that is not text.
example : rejected (magic ++ [0x01, 0xA0, 0x00]) = some .missingType := by decide
example : rejected (magic ++ [0x08, 0xA1, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x01, 0x00]) =
    some .missingType := by decide
-- A non-string key, a duplicate `$type`, keys out of order.
example : rejected (magic ++ [0x0A, 0xA2, 0x01, 0x60, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60,
    0x00]) = some .badMetadata := by decide
example : rejected (magic ++ [0x0F, 0xA2, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60,
    0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60, 0x00]) = some .badMetadata := by decide
example : rejected (magic ++ [0x0B, 0xA2, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x60,
    0x61, 0x7E, 0x60, 0x00]) = some .badMetadata := by decide
-- The length prefix must be the exact size: too short, or with padding.
example : rejected (magic ++ [0x07] ++ emptyType ++ [0x00]) = some .badMetadata := by decide
example : rejected (magic ++ [0x09] ++ emptyType ++ [0x00, 0x00]) = some .badMetadata := by
  decide
-- A CID with a codec DASL does not allow (`51`), and a NaN.
example : rejected (magic ++ [0x33] ++ linkType 0x51 ++ [0x00]) = some .badMetadata := by decide
example : rejected (magic ++ [0x13] ++ floatType [0x7F, 0xF8, 0, 0, 0, 0, 0, 0] ++ [0x00]) =
    some .badMetadata := by decide
-- A non-UTF-8 `$type`.
example : rejected (magic ++ [0x09, 0xA1, 0x65, 0x24, 0x74, 0x79, 0x70, 0x65, 0x61, 0xFF, 0x00]) =
    some .badMetadata := by decide

/-! ## Rejected archives: data pairs -/

-- An empty key with no value, a key length beyond the input, truncated key prefixes.
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00]) = some .badLength := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x01]) = some .truncated := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x80]) = some .badLength := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x02, 0xAA]) = some .truncated := by
  decide
-- Non-minimal key and value length prefixes.
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x80, 0x00, 0x00, 0x00]) =
    some .badLength := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x81, 0x00, 0xAA, 0x00, 0x00]) =
    some .badLength := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x80, 0x00, 0x00]) =
    some .badLength := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x81, 0x00, 0xBB, 0x00]) =
    some .badLength := by decide
-- A key with no value, a value length beyond the input, a truncated value prefix.
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x01, 0xAA]) = some .badLength := by
  decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x01, 0xAA, 0x01]) =
    some .truncated := by decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x00, 0x80]) = some .badLength := by
  decide
example : rejected (magic ++ [0x08] ++ emptyType ++ [0x01, 0x01, 0xAA, 0x02, 0xBB]) =
    some .truncated := by decide

/-! ## Rendering -/

-- The renderer emits the fixtures above: here through the canonicity theorem, from the parse.
example : render? ⟨.map [(.text typeKey, .text [0x61, 0x62, 0x63])],
    [⟨[0xAA], [0xBB]⟩, ⟨[0xCC, 0xDD], [0xEE, 0xFF]⟩]⟩ =
    some (magic ++ [0x0B] ++ abcType ++
      [0x01, 0x01, 0xAA, 0x01, 0xBB, 0x01, 0x02, 0xCC, 0xDD, 0x02, 0xEE, 0xFF, 0x00]) :=
  renderWith?_parseWith? (by rfl)
-- Unsorted metadata, or metadata without `$type`, is not rendered.
example : render? ⟨.map [(.text typeKey, .text []), (.text [0x7E], .text [])], []⟩ = none := by
  decide
example : render? ⟨.map [], []⟩ = none := by decide
-- Limits reject what exceeds them and keep the rest.
example : (parseLimited? profile { key := some 1 } (magic ++ [0x0B] ++ abcType ++
    [0x01, 0x02, 0xCC, 0xDD, 0x00, 0x00])).toOption.isNone := by decide
example : (parseLimited? profile { key := some 2 } (magic ++ [0x0B] ++ abcType ++
    [0x01, 0x02, 0xCC, 0xDD, 0x00, 0x00])).toOption.isSome := by decide

end Silmaril.Formats.Dasl.Star.Examples
