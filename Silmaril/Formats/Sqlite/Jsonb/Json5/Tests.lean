module

import Silmaril.Formats.Sqlite.Jsonb.Json5.Thms
meta import Silmaril.Formats.Sqlite.Jsonb.Json5.Defs
meta import Silmaril.Formats.Sqlite.Jsonb.Json.Defs
meta import Silmaril.Formats.Sqlite.Jsonb.Defs
meta import Silmaril.Formats.Json.Tree.Defs
meta import Silmaril.Formats.Bytes

/-! # Oracle tests for feature-gated SQLite 3.54.1 JSON5-to-RFC normalization

Every raw JSONB hex fixture below was captured directly from the vendored
SQLite 3.54.1 amalgamation (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`).
-/

namespace Silmaril.Formats.Sqlite.Jsonb.Json5.Tests

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
open Silmaril.Formats.Sqlite.Jsonb.Json5
open Silmaril.Formats.Json (Decimal Units Tree stringUnits)

private meta def bytes (xs : List UInt8) : Bytes := Bytes.ofList xs
private meta def utf8 (s : String) : Bytes := ⟨s.toUTF8⟩

mutual
  private meta def treeBeq : Tree.Rfc → Tree.Rfc → Bool
    | .scalar a, .scalar b => a == b
    | .array xs, .array ys => treeListBeq xs ys
    | .object xs, .object ys => treeMembersBeq xs ys
    | _, _ => false

  private meta def treeListBeq : List Tree.Rfc → List Tree.Rfc → Bool
    | [], [] => true
    | x :: xs, y :: ys => treeBeq x y && treeListBeq xs ys
    | _, _ => false

  private meta def treeMembersBeq : List (Units × Tree.Rfc) → List (Units × Tree.Rfc) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && treeBeq v1 v2 && treeMembersBeq xs ys
    | _, _ => false
end

private meta instance : BEq Tree.Rfc := ⟨treeBeq⟩

/-! ## `JSONB_INT5` oracle cases -/

-- `0x1a` → `26` (`json_valid(json(...), 1) = 1`)
#guard (decode? (bytes [0x44, 0x30, 0x78, 0x31, 0x61])).bind (toJsonTreeWith? .normalizeJson5) ==
  some (Tree.number ⟨false, 26, 0⟩)
#guard (decode? (bytes [0x44, 0x30, 0x78, 0x31, 0x61])).bind (toJsonTreeWith? .strictRfc) == none

-- `-0xFF` → `-255`
#guard (decode? (bytes [0x54, 0x2d, 0x30, 0x78, 0x46, 0x46])).bind toJsonTreeJson5? ==
  some (Tree.number ⟨true, 255, 0⟩)

-- `0xFFFFFFFFFFFFFFFF` → `18446744073709551615` (`2^64 - 1`, max representable u64)
#guard (decode? (bytes ([0xc4, 0x12] ++ "0xFFFFFFFFFFFFFFFF".toUTF8.toList))).bind toJsonTreeJson5? ==
  some (Tree.number ⟨false, 18446744073709551615, 0⟩)

-- `0x0000000000000000001` → `1` (leading zeros do not trigger u64 overflow)
#guard (decode? (bytes ([0xc4, 0x15] ++ "0x0000000000000000001".toUTF8.toList))).bind toJsonTreeJson5? ==
  some (Tree.number ⟨false, 1, 0⟩)

-- `0x10000000000000000` (`2^64`, SQLite emits `9.0e999`) → explicit `int5Overflow`
#guard parseInt5Decimal (utf8 "0x10000000000000000") == .error (.int5Overflow (utf8 "0x10000000000000000"))

/-! ## `JSONB_FLOAT5` oracle cases -/

-- `.5` → `0.5`
#guard (decode? (bytes [0x26, 0x2e, 0x35])).bind toJsonTreeJson5? ==
  some (Tree.number ⟨false, 5, -1⟩)

-- `-.5` → `-0.5`
#guard (decode? (bytes [0x36, 0x2d, 0x2e, 0x35])).bind toJsonTreeJson5? ==
  some (Tree.number ⟨true, 5, -1⟩)

-- `1.` → `1.0` (`10 * 10^-1`)
#guard (decode? (bytes [0x26, 0x31, 0x2e])).bind toJsonTreeJson5? ==
  some (Tree.number ⟨false, 10, -1⟩)

-- `1.e2` → `1.0e2` (`10 * 10^1`)
#guard (decode? (bytes [0x46, 0x31, 0x2e, 0x65, 0x32])).bind toJsonTreeJson5? ==
  some (Tree.number ⟨false, 10, 1⟩)

-- `00.5` (valid `FLOAT5`, SQLite emits non-RFC `00.5` with `json_valid(_, 1) = 0`) → `nonRfcFloat5`
#guard parseFloat5Decimal (utf8 "00.5") == .error (.nonRfcFloat5 (utf8 "00.5"))

/-! ## `JSONB_TEXT5` oracle cases -/

-- `'a\'b'` (`49 61 5C 27 62`) → `"a'b"`
#guard (decode? (bytes [0x49, 0x61, 0x5c, 0x27, 0x62])).bind toJsonTreeJson5? ==
  some (Tree.string (stringUnits "a'b"))

-- `'\v\0\x41'` (`89 5C 76 5C 30 5C 78 34 31`) → `[0x000b, 0x0000, 0x0041]`
#guard (decode? (bytes [0x89, 0x5c, 0x76, 0x5c, 0x30, 0x5c, 0x78, 0x34, 0x31])).bind toJsonTreeJson5? ==
  some (Tree.string [0x000b, 0x0000, 0x0041])

-- `'a"b'` (`39 61 22 62`, raw `"`) → `"a\"b"`
#guard (decode? (bytes [0x39, 0x61, 0x22, 0x62])).bind toJsonTreeJson5? ==
  some (Tree.string (stringUnits "a\"b"))

-- Line continuations `\\\n` (`49 61 5C 0A 62`) and `\\\r\n` (`59 61 5C 0D 0A 62`) → `"ab"`
#guard (decode? (bytes [0x49, 0x61, 0x5c, 0x0a, 0x62])).bind toJsonTreeJson5? ==
  some (Tree.string (stringUnits "ab"))
#guard (decode? (bytes [0x59, 0x61, 0x5c, 0x0d, 0x0a, 0x62])).bind toJsonTreeJson5? ==
  some (Tree.string (stringUnits "ab"))

-- SQLite 3.54.1 quirk: `\xZZ` (`49 5C 78 5A 5A`) passes `json_valid(_, 8)` but emits invalid `"\u00ZZ"`
#guard decodeText5Units (utf8 "\\xZZ") == .error (.invalidText5Escape (utf8 "\\xZZ"))
-- `\0` followed by digit rejected:
#guard decodeText5Units (utf8 "\\01") == .error (.invalidText5Escape (utf8 "\\01"))

/-! ## Object with `TEXT5` duplicate keys & JSON5 values (`{'k\x31': .5, 'k\x31': 0x10}`) -/

#guard (decode? (bytes [
    0xcc, 0x14,
    0x59, 0x6b, 0x5c, 0x78, 0x33, 0x31, 0x26, 0x2e, 0x35,
    0x59, 0x6b, 0x5c, 0x78, 0x33, 0x31, 0x44, 0x30, 0x78, 0x31, 0x30
  ])).bind toJsonTreeJson5? ==
  some (.object [
    (stringUnits "k1", Tree.number ⟨false, 5, -1⟩),
    (stringUnits "k1", Tree.number ⟨false, 16, 0⟩)
  ])

end Silmaril.Formats.Sqlite.Jsonb.Json5.Tests
