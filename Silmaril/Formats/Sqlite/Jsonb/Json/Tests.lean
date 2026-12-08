module

import Silmaril.Formats.Sqlite.Jsonb.Json.Thms
meta import Silmaril.Formats.Sqlite.Jsonb.Json.Defs
meta import Silmaril.Formats.Sqlite.Jsonb.Defs
meta import Silmaril.Formats.Json.Tree.Defs
meta import Silmaril.Formats.Bytes

/-! # Oracle fixture tests for SQLite JSONB ↔ faithful JSON tree correspondence

Every raw JSONB hex fixture below was verified byte-for-byte against both
SQLite 3.54.1 (`corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c`)
and SQLite 3.46.1 (`python3` `sqlite3`).
-/

namespace Silmaril.Formats.Sqlite.Jsonb.Json.Tests

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Jsonb
open Silmaril.Formats.Sqlite.Jsonb.Json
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

/-! ## Raw SQLite 3.54.1 / 3.46.1 JSONB fixtures decoded to `Json.Tree.Rfc` -/

-- `-0` preserved with `negative = true`:
#guard (decode? (bytes [0x23, 0x2d, 0x30])).bind toJsonTree? ==
  some (Tree.number ⟨true, 0, 0⟩)

-- 30-digit arbitrary-precision integer (`123456789012345678901234567890`) preserved without float rounding:
#guard (decode? (bytes (
    [0xc3, 0x1e] ++ "123456789012345678901234567890".toUTF8.toList))).bind toJsonTree? ==
  some (Tree.number ⟨false, 123456789012345678901234567890, 0⟩)

-- `1.25` → `125 * 10^-2`:
#guard (decode? (bytes [0x45, 0x31, 0x2e, 0x32, 0x35])).bind toJsonTree? ==
  some (Tree.number ⟨false, 125, -2⟩)

-- `1.25e-3` → `125 * 10^-5`:
#guard (decode? (bytes [0x75, 0x31, 0x2e, 0x32, 0x35, 0x65, 0x2d, 0x33])).bind toJsonTree? ==
  some (Tree.number ⟨false, 125, -5⟩)

-- `0e5` → `0 * 10^5`:
#guard (decode? (bytes [0x35, 0x30, 0x65, 0x35])).bind toJsonTree? ==
  some (Tree.number ⟨false, 0, 5⟩)

-- `"hello"` (`JSONB_TEXT`):
#guard (decode? (bytes [0x57, 0x68, 0x65, 0x6c, 0x6c, 0x6f])).bind toJsonTree? ==
  some (Tree.string (stringUnits "hello"))

-- `"a\"b\\c\nd\u0041"` (`JSONB_TEXTJ`):
#guard (decode? (bytes [0xc8, 0x10, 0x61, 0x5c, 0x22, 0x62, 0x5c, 0x5c, 0x63,
                        0x5c, 0x6e, 0x64, 0x5c, 0x75, 0x30, 0x30, 0x34, 0x31])).bind toJsonTree? ==
  some (Tree.string (stringUnits "a\"b\\c\ndA"))

-- Surrogate pair `"\ud83d\ude00"` preserved as UTF-16 code units:
#guard (decode? (bytes [0xc8, 0x0c, 0x5c, 0x75, 0x64, 0x38, 0x33, 0x64,
                        0x5c, 0x75, 0x64, 0x65, 0x30, 0x30])).bind toJsonTree? ==
  some (Tree.string [0xd83d, 0xde00])

-- Lone surrogate `"\ud800"` preserved losslessly without UTF-8 rejection:
#guard (decode? (bytes [0x68, 0x5c, 0x75, 0x64, 0x38, 0x30, 0x30])).bind toJsonTree? ==
  some (Tree.string [0xd800])

-- Mixed nested array `[null,true,false,42,3.14,"x",[],{}]`:
#guard (decode? (bytes [0xcb, 0x0f, 0x00, 0x01, 0x02, 0x23, 0x34, 0x32,
                        0x45, 0x33, 0x2e, 0x31, 0x34, 0x17, 0x78, 0x0b, 0x0c])).bind toJsonTree? ==
  some (.array [
    .null,
    .bool true,
    .bool false,
    Tree.number ⟨false, 42, 0⟩,
    Tree.number ⟨false, 314, -2⟩,
    Tree.string (stringUnits "x"),
    .array [],
    .object []
  ])

-- Object with duplicate keys and specific member order `{"b":2,"a":1,"b":3}`:
#guard (decode? (bytes [0xcc, 0x0c, 0x17, 0x62, 0x13, 0x32, 0x17, 0x61, 0x13, 0x31,
                        0x17, 0x62, 0x13, 0x33])).bind toJsonTree? ==
  some (.object [
    (stringUnits "b", Tree.number ⟨false, 2, 0⟩),
    (stringUnits "a", Tree.number ⟨false, 1, 0⟩),
    (stringUnits "b", Tree.number ⟨false, 3, 0⟩)
  ])

-- JSON5 tags return `none` under the strict RFC 8259 tree projection:
#guard toJsonTree? (.int5 (utf8 "0x1a")) == none
#guard toJsonTree? (.float5 (utf8 ".5")) == none
#guard toJsonTree? (.text .text5 (utf8 "\\x41")) == none

-- `TEXTRAW` decodes to `Json.Units` when valid UTF-8, and `none` when invalid UTF-8:
#guard toJsonTree? (.text .textRaw (utf8 "a\"b")) == some (Tree.string (stringUnits "a\"b"))
#guard toJsonTree? (.text .textRaw (bytes [0xff, 0xfe])) == none

/-! ## JSON text rendering correspondence -/

#guard renderJson? (.object [
    (⟨.text, utf8 "b"⟩, .int (utf8 "2")),
    (⟨.text, utf8 "a"⟩, .int (utf8 "1")),
    (⟨.text, utf8 "b"⟩, .int (utf8 "3"))
  ]) == some "{\"b\":2,\"a\":1,\"b\":3}"

#guard renderJson? (.text .textRaw (utf8 "a\"b\nc")) == some "\"a\\\"b\\nc\""

/-! ## End-to-end `Tree.Rfc → Jsonb.Node → Bytes → Jsonb.Node → Tree.Rfc` -/

private meta def sampleTree : Tree.Rfc :=
  .object [
    (stringUnits "dup", Tree.number ⟨true, 0, 0⟩),
    ([0xd800], Tree.string [0xd83d, 0xde00]),
    (stringUnits "dup", .array [Tree.number ⟨false, 125, -5⟩, .null, .bool false])
  ]

#guard (decode? (encode (ofJsonTree sampleTree))).bind toJsonTree? == some sampleTree
#guard (decodeCanonical (encode (ofJsonTree sampleTree))).toOption.bind toJsonTree? == some sampleTree

end Silmaril.Formats.Sqlite.Jsonb.Json.Tests
