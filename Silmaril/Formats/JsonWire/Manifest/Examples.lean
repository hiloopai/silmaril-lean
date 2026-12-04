module

import Silmaril.Formats.JsonWire.Thms
import Silmaril.Prelude.Span.Defs
import Silmaril.Prelude.Bytes.Thms

/-! # Token-partition manifests checked against the JSON reader

An untrusted producer ([`tools/json-partition`](../../../../../tools/json-partition/json_partition.py))
lists every token of a JSON, JSONC or JSON Lines input as a half-open byte span, including
whitespace, comments and line ends. This module checks its output with landed APIs and keeps
these claims apart:

* **coverage**: the rows partition the input in order (`partitions`);
* **reassembly**: the slices concatenate back to the paired input (`serialize?`). This is
  relative to whatever `Bytes` the rows are paired with, so it does not pin the bytes;
* **grammar**: the proven reader `parseCst?` returns exactly these rows, so the input is in
  `JsonBytes.language .rfc8259` (`parse?_isSome_iff`);
* **shape**: a subtree's relative content placed at two offsets, and two `KBytes` ropes over
  the same leaves;
* **byte identity**: an exact comparison with literal leaves (`cstRope_toList`). Only this
  check fixes the bytes. The manifest's `sha256`, inline hex and `content_key` are not
  checked here and are not evidence.

A same-width edit that keeps the syntax (one digit for another) passes coverage, reassembly
and grammar, and only the leaf comparison rejects it (`digitEdit` below).

A manifest can pass coverage and reassembly and still fail grammar (`mislabelled` below).
The data between `BEGIN GENERATED` and `END GENERATED` markers is written by
`python3 tools/json-partition/json_partition.py lean`. See
[the project page](../../../../../docs/projects/json-partition.md).

RFC 8259 has no comments, so `tinyJsonc` is read with the `jsonc` dialect. A line comment
ends before its line feed, which then belongs to the following whitespace token. -/

namespace Silmaril.Formats.JsonWire.Manifest.Examples

/-- A manifest row: kind, start, exclusive stop. -/
abbrev Row := TokenKind × Nat × Nat

def located {κ : Type} (rows : List (κ × Nat × Nat)) : List (Located κ) :=
  rows.map fun (kind, start, stop) => ⟨kind, ⟨start, stop⟩⟩

/-- The rows of the reader's lossless concrete syntax, if it accepts the input. -/
def readerRows (dialect : Dialect) (source : Bytes) : Option (List Row) :=
  (parseCst? dialect source).map fun cst =>
    cst.events.map fun event => (event.kind, event.span.start, event.span.stop)

/-! ## One JSON document: CRLF whitespace, escapes, multibyte strings -/

-- BEGIN GENERATED json
def tinyJson : Bytes := ⟨"{\"name\": \"caf\\u00e9 \\\"ok\\\"\", \"emoji\":\"😀猫\",\r\n\t\"n\": [-1.5e3, 0, true, null],\r\n  \"nested\": {\"a\": [], \"b\": {\"c\": \"é\"}}}\n".toUTF8⟩

def tinyJsonRows : List Row :=
  [(.objectOpen, 0, 1), (.string, 1, 7), (.colon, 7, 8), (.whitespace, 8, 9),
   (.string, 9, 27), (.comma, 27, 28), (.whitespace, 28, 29), (.string, 29, 36),
   (.colon, 36, 37), (.string, 37, 46), (.comma, 46, 47), (.whitespace, 47, 50),
   (.string, 50, 53), (.colon, 53, 54), (.whitespace, 54, 55), (.arrayOpen, 55, 56),
   (.number, 56, 62), (.comma, 62, 63), (.whitespace, 63, 64), (.number, 64, 65),
   (.comma, 65, 66), (.whitespace, 66, 67), (.literal, 67, 71), (.comma, 71, 72),
   (.whitespace, 72, 73), (.literal, 73, 77), (.arrayClose, 77, 78), (.comma, 78, 79),
   (.whitespace, 79, 83), (.string, 83, 91), (.colon, 91, 92), (.whitespace, 92, 93),
   (.objectOpen, 93, 94), (.string, 94, 97), (.colon, 97, 98), (.whitespace, 98, 99),
   (.arrayOpen, 99, 100), (.arrayClose, 100, 101), (.comma, 101, 102), (.whitespace, 102, 103),
   (.string, 103, 106), (.colon, 106, 107), (.whitespace, 107, 108), (.objectOpen, 108, 109),
   (.string, 109, 112), (.colon, 112, 113), (.whitespace, 113, 114), (.string, 114, 118),
   (.objectClose, 118, 119), (.objectClose, 119, 120), (.objectClose, 120, 121), (.whitespace, 121, 122)]
-- END GENERATED json

example : partitions tinyJson (located tinyJsonRows) = true := by decide +kernel
example : serialize? tinyJson (located tinyJsonRows) = some tinyJson := by decide +kernel
example : readerRows .rfc8259 tinyJson = some tinyJsonRows := by decide +kernel

theorem tinyJson_mem : tinyJson.toList ∈ JsonBytes.language .rfc8259 :=
  (parse?_isSome_iff _).1 (by rw [Bytes.ofList_toList]; decide +kernel)

/-! ### Rejected manifests

Each is rejected by one check and not necessarily by the others. -/

/-- The first two rows merged: a gap-free partition that the reader does not produce. -/
def merged : List Row :=
  match tinyJsonRows with
  | (_, a, _) :: (_, _, b) :: rest => (.string, a, b) :: rest
  | rows => rows

/-- Every kind kept but the second row relabelled. -/
def mislabelled : List Row :=
  match tinyJsonRows with
  | first :: (_, a, b) :: rest => first :: (.number, a, b) :: rest
  | rows => rows

example : partitions tinyJson (located merged) = true ∧
    readerRows .rfc8259 tinyJson ≠ some merged := by decide +kernel
example : partitions tinyJson (located mislabelled) = true ∧
    serialize? tinyJson (located mislabelled) = some tinyJson ∧
    readerRows .rfc8259 tinyJson ≠ some mislabelled := by decide +kernel
-- A dropped row leaves a gap, a repeated row overlaps, swapped rows are out of order.
example : partitions tinyJson (located (tinyJsonRows.eraseIdx 3)) = false := by decide +kernel
example : partitions tinyJson (located (tinyJsonRows.take 3 ++ tinyJsonRows.drop 2)) = false := by
  decide +kernel
example : partitions tinyJson (located (tinyJsonRows.take 1 ++ ((tinyJsonRows.drop 1).take 2).reverse ++
    tinyJsonRows.drop 3)) = false := by decide +kernel
-- Malformed inputs: a trailing comma, a raw control byte in a string, an invalid UTF-8 byte.
example : readerRows .rfc8259 ⟨"[1,]".toUTF8⟩ = none := by decide +kernel
example : readerRows .rfc8259 (Bytes.ofList [0x22, 0x0A, 0x22]) = none := by decide +kernel
example : readerRows .rfc8259 (Bytes.ofList [0x22, 0xC3, 0x22]) = none := by decide +kernel

/-! ## JSONC: comments are trivia tokens -/

-- BEGIN GENERATED jsonc
def tinyJsonc : Bytes := ⟨"{ // note\n  \"a\": /* inline */ 1,\n  \"b\": [2]\n}\n".toUTF8⟩

def tinyJsoncRows : List Row :=
  [(.objectOpen, 0, 1), (.whitespace, 1, 2), (.comment, 2, 9), (.whitespace, 9, 12),
   (.string, 12, 15), (.colon, 15, 16), (.whitespace, 16, 17), (.comment, 17, 29),
   (.whitespace, 29, 30), (.number, 30, 31), (.comma, 31, 32), (.whitespace, 32, 35),
   (.string, 35, 38), (.colon, 38, 39), (.whitespace, 39, 40), (.arrayOpen, 40, 41),
   (.number, 41, 42), (.arrayClose, 42, 43), (.whitespace, 43, 44), (.objectClose, 44, 45),
   (.whitespace, 45, 46)]
-- END GENERATED jsonc

example : partitions tinyJsonc (located tinyJsoncRows) = true := by decide +kernel
example : readerRows .jsonc tinyJsonc = some tinyJsoncRows := by decide +kernel
example : readerRows .rfc8259 tinyJsonc = none := by decide +kernel

/-! ## JSON Lines: physical lines, then per-line tokens

A line is `⟨start, contentStop, stop, rows⟩`. The delimiter `[contentStop, stop)` is LF,
CRLF, or empty on the last line. Its content contains no LF and is one JSON text whose
reader rows, shifted by `start`, are the manifest's rows. The physical partition of the file
uses `none` for a delimiter. Unlike `JsonLines.Records`, a CR before LF is part of the
delimiter here, not trailing whitespace of the record. -/

structure Line where
  start : Nat
  contentStop : Nat
  stop : Nat
  rows : List Row

def Line.physical (line : Line) : List (Option TokenKind × Nat × Nat) :=
  line.rows.map (fun (k, a, b) => (some k, a, b)) ++
    if line.contentStop < line.stop then [(none, line.contentStop, line.stop)] else []

def shift (by_ : Nat) (rows : List Row) : List Row :=
  rows.map fun (k, a, b) => (k, a + by_, b + by_)

/-- The delimiter is LF or CRLF, or the line is last and unterminated; the content has no LF
and the reader's rows match. -/
def Line.check (source : Bytes) (last : Bool) (line : Line) : Bool :=
  match source.slice? line.start (some line.contentStop),
      source.slice? line.contentStop (some line.stop) with
  | some content, some delimiter =>
    (delimiter.toList == [10] || delimiter.toList == [13, 10] || (last && delimiter.toList == [])) &&
      !content.toList.contains 10 &&
      (readerRows .rfc8259 content).map (shift line.start) == some line.rows
  | _, _ => false

def checkLines (source : Bytes) (lines : List Line) : Bool :=
  partitions source (located (lines.flatMap Line.physical)) &&
    (lines.zipIdx.all fun (line, i) => line.check source (i + 1 == lines.length))

-- BEGIN GENERATED jsonl
def tinyJsonl : Bytes := ⟨"{\"a\":1}\r\n[\"é\", \"\\n\", 2]\n {\"b\" : [true]} \r\n\"last\"".toUTF8⟩

def tinyJsonlLines : List Line := [
  ⟨0, 7, 9,
    [(.objectOpen, 0, 1), (.string, 1, 4), (.colon, 4, 5), (.number, 5, 6),
   (.objectClose, 6, 7)]⟩,
  ⟨9, 24, 25,
    [(.arrayOpen, 9, 10), (.string, 10, 14), (.comma, 14, 15), (.whitespace, 15, 16),
   (.string, 16, 20), (.comma, 20, 21), (.whitespace, 21, 22), (.number, 22, 23),
   (.arrayClose, 23, 24)]⟩,
  ⟨25, 41, 43,
    [(.whitespace, 25, 26), (.objectOpen, 26, 27), (.string, 27, 30), (.whitespace, 30, 31),
   (.colon, 31, 32), (.whitespace, 32, 33), (.arrayOpen, 33, 34), (.literal, 34, 38),
   (.arrayClose, 38, 39), (.objectClose, 39, 40), (.whitespace, 40, 41)]⟩,
  ⟨43, 49, 49,
    [(.string, 43, 49)]⟩]
-- END GENERATED jsonl

example : checkLines tinyJsonl tinyJsonlLines = true := by decide +kernel
-- The whole file is not one JSON text.
example : readerRows .rfc8259 tinyJsonl = none := by decide +kernel
-- A CR alone is not a delimiter: the file shortened by one byte loses the CRLF's LF.
example : checkLines ⟨"{}\r".toUTF8⟩ [⟨0, 2, 3, [(.objectOpen, 0, 1), (.objectClose, 1, 2)]⟩] = false := by
  decide +kernel
-- An empty line is not a record.
example : checkLines ⟨"1\n\n2".toUTF8⟩
    [⟨0, 1, 2, [(.number, 0, 1)]⟩, ⟨2, 2, 3, []⟩, ⟨3, 4, 4, [(.number, 3, 4)]⟩] = false := by
  decide +kernel

/-! ## A local edit reuses an unchanged subtree's definition

`tinyEdit` replaces the first string value with a shorter one. The `subtree` definition below
was generated from `tinyJson` with spans relative to the subtree's start. Both documents use
that one definition: only the placement (`before`, `after`) differs. The checks place it with
`Span.Relative.reconstruct` and compare with the reader's rows of each document. -/

-- BEGIN GENERATED edit
def tinyEdit : Bytes := ⟨"{\"name\": \"tea\", \"emoji\":\"😀猫\",\r\n\t\"n\": [-1.5e3, 0, true, null],\r\n  \"nested\": {\"a\": [], \"b\": {\"c\": \"é\"}}}\n".toUTF8⟩

/-- `member` content with spans relative to its own start. -/
def subtree : List (TokenKind × Span.Relative) :=
  [(.string, ⟨0, 8⟩), (.colon, ⟨8, 1⟩), (.whitespace, ⟨9, 1⟩), (.objectOpen, ⟨10, 1⟩),
   (.string, ⟨11, 3⟩), (.colon, ⟨14, 1⟩), (.whitespace, ⟨15, 1⟩), (.arrayOpen, ⟨16, 1⟩),
   (.arrayClose, ⟨17, 1⟩), (.comma, ⟨18, 1⟩), (.whitespace, ⟨19, 1⟩), (.string, ⟨20, 3⟩),
   (.colon, ⟨23, 1⟩), (.whitespace, ⟨24, 1⟩), (.objectOpen, ⟨25, 1⟩), (.string, ⟨26, 3⟩),
   (.colon, ⟨29, 1⟩), (.whitespace, ⟨30, 1⟩), (.string, ⟨31, 4⟩), (.objectClose, ⟨35, 1⟩),
   (.objectClose, ⟨36, 1⟩)]

/-- Placements: (first token, absolute span) in the original and the edit. -/
def before : Nat × Span.Absolute := (29, ⟨83, 37⟩)
def after : Nat × Span.Absolute := (29, ⟨70, 37⟩)
-- END GENERATED edit

/-- Place relative rows inside `parent`, failing if any does not fit. -/
def place (parent : Span.Absolute) (rows : List (TokenKind × Span.Relative)) : Option (List Row) :=
  rows.mapM fun (kind, span) => (span.reconstruct parent).map fun a => (kind, a.start, a.stop)

/-- The placed subtree is the reader's rows from `first` on. -/
def placedIn (dialect : Dialect) (source : Bytes) (placement : Nat × Span.Absolute) : Bool :=
  match readerRows dialect source, place placement.2 subtree with
  | some rows, some placed => (rows.drop placement.1).take placed.length == placed
  | _, _ => false

example : placedIn .rfc8259 tinyJson before = true := by decide +kernel
example : placedIn .rfc8259 tinyEdit after = true := by decide +kernel
example : before.2.start ≠ after.2.start := by decide
-- The subtree's bytes are equal; the digest in the manifest was only a cache key.
example : tinyJson.slice? before.2.start (some before.2.stop) =
    tinyEdit.slice? after.2.start (some after.2.stop) := by decide +kernel

/-! ## A CST-ordered rope and a balanced index over the same leaves

One `KBytes` leaf per token of `tinyJson`. `cstRope` groups them by CST node, `balancedRope`
is left-balanced. Both hold the input's bytes, and a token is read back through the balanced
index at its absolute offset. -/

-- BEGIN GENERATED kbytes
def leaf0 : KBytes := .leaf 1 0x7b
def leaf1 : KBytes := .leaf 6 0x22656d616e22
def leaf2 : KBytes := .leaf 1 0x3a
def leaf3 : KBytes := .leaf 1 0x20
def leaf4 : KBytes := .leaf 18 0x22225c6b6f225c2039653030755c66616322
def leaf5 : KBytes := .leaf 1 0x2c
def leaf6 : KBytes := .leaf 1 0x20
def leaf7 : KBytes := .leaf 7 0x22696a6f6d6522
def leaf8 : KBytes := .leaf 1 0x3a
def leaf9 : KBytes := .leaf 9 0x22ab8ce780989ff022
def leaf10 : KBytes := .leaf 1 0x2c
def leaf11 : KBytes := .leaf 3 0x90a0d
def leaf12 : KBytes := .leaf 3 0x226e22
def leaf13 : KBytes := .leaf 1 0x3a
def leaf14 : KBytes := .leaf 1 0x20
def leaf15 : KBytes := .leaf 1 0x5b
def leaf16 : KBytes := .leaf 6 0x3365352e312d
def leaf17 : KBytes := .leaf 1 0x2c
def leaf18 : KBytes := .leaf 1 0x20
def leaf19 : KBytes := .leaf 1 0x30
def leaf20 : KBytes := .leaf 1 0x2c
def leaf21 : KBytes := .leaf 1 0x20
def leaf22 : KBytes := .leaf 4 0x65757274
def leaf23 : KBytes := .leaf 1 0x2c
def leaf24 : KBytes := .leaf 1 0x20
def leaf25 : KBytes := .leaf 4 0x6c6c756e
def leaf26 : KBytes := .leaf 1 0x5d
def leaf27 : KBytes := .leaf 1 0x2c
def leaf28 : KBytes := .leaf 4 0x20200a0d
def leaf29 : KBytes := .leaf 8 0x2264657473656e22
def leaf30 : KBytes := .leaf 1 0x3a
def leaf31 : KBytes := .leaf 1 0x20
def leaf32 : KBytes := .leaf 1 0x7b
def leaf33 : KBytes := .leaf 3 0x226122
def leaf34 : KBytes := .leaf 1 0x3a
def leaf35 : KBytes := .leaf 1 0x20
def leaf36 : KBytes := .leaf 1 0x5b
def leaf37 : KBytes := .leaf 1 0x5d
def leaf38 : KBytes := .leaf 1 0x2c
def leaf39 : KBytes := .leaf 1 0x20
def leaf40 : KBytes := .leaf 3 0x226222
def leaf41 : KBytes := .leaf 1 0x3a
def leaf42 : KBytes := .leaf 1 0x20
def leaf43 : KBytes := .leaf 1 0x7b
def leaf44 : KBytes := .leaf 3 0x226322
def leaf45 : KBytes := .leaf 1 0x3a
def leaf46 : KBytes := .leaf 1 0x20
def leaf47 : KBytes := .leaf 4 0x22a9c322
def leaf48 : KBytes := .leaf 1 0x7d
def leaf49 : KBytes := .leaf 1 0x7d
def leaf50 : KBytes := .leaf 1 0x7d
def leaf51 : KBytes := .leaf 1 0xa

/-- Concatenation in CST order: one `++` group per node. -/
def cstRope : KBytes :=
  ((leaf0 ++ (leaf1 ++ leaf2 ++ leaf3 ++ leaf4) ++ leaf5 ++ leaf6 ++ (leaf7 ++ leaf8 ++ leaf9) ++ leaf10 ++ leaf11 ++ (leaf12 ++ leaf13 ++ leaf14 ++ (leaf15 ++ leaf16 ++ leaf17 ++ leaf18 ++ leaf19 ++ leaf20 ++ leaf21 ++ leaf22 ++ leaf23 ++ leaf24 ++ leaf25 ++ leaf26)) ++ leaf27 ++ leaf28 ++ (leaf29 ++ leaf30 ++ leaf31 ++ (leaf32 ++ (leaf33 ++ leaf34 ++ leaf35 ++ (leaf36 ++ leaf37)) ++ leaf38 ++ leaf39 ++ (leaf40 ++ leaf41 ++ leaf42 ++ (leaf43 ++ (leaf44 ++ leaf45 ++ leaf46 ++ leaf47) ++ leaf48)) ++ leaf49)) ++ leaf50) ++ leaf51)

/-- A left-balanced index over the same leaves. -/
def balancedRope : KBytes :=
  ((((((leaf0 ++ leaf1) ++ (leaf2 ++ leaf3)) ++ ((leaf4 ++ leaf5) ++ (leaf6 ++ leaf7))) ++ (((leaf8 ++ leaf9) ++ (leaf10 ++ leaf11)) ++ ((leaf12 ++ leaf13) ++ (leaf14 ++ leaf15)))) ++ ((((leaf16 ++ leaf17) ++ (leaf18 ++ leaf19)) ++ ((leaf20 ++ leaf21) ++ (leaf22 ++ leaf23))) ++ (((leaf24 ++ leaf25) ++ (leaf26 ++ leaf27)) ++ ((leaf28 ++ leaf29) ++ (leaf30 ++ leaf31))))) ++ (((((leaf32 ++ leaf33) ++ (leaf34 ++ leaf35)) ++ ((leaf36 ++ leaf37) ++ (leaf38 ++ leaf39))) ++ (((leaf40 ++ leaf41) ++ (leaf42 ++ leaf43)) ++ ((leaf44 ++ leaf45) ++ (leaf46 ++ leaf47)))) ++ ((leaf48 ++ leaf49) ++ (leaf50 ++ leaf51))))
-- END GENERATED kbytes

theorem cstRope_toList : cstRope.toList = tinyJson.toList := by decide +kernel

theorem balancedRope_toList : balancedRope.toList = cstRope.toList :=
  KBytes.toList_eq_of_sameBytes 65536 _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

example : readerRows .rfc8259 ⟨cstRope.toByteArray⟩ = some tinyJsonRows := by decide +kernel
-- The escaped-and-accented string token, read through the balanced index.
example : tinyJsonRows[4]? = some (.string, 9, 27) ∧
    balancedRope.readLE 9 (27 - 9) = some (leaf4.read 0 leaf4.len) := by decide +kernel

/-! ### A same-width edit is caught only by the exact leaf comparison

`digitEdit` changes the number `0` at byte 64 to `1`. The manifest rows still partition it,
reassemble it and are exactly the reader's rows, so coverage, reassembly and grammar all
accept it. The literal leaves reject it. -/

def setByte (b : Bytes) (i : Nat) (v : UInt8) : Bytes := Bytes.ofList (b.toList.set i v)

def digitEdit : Bytes := setByte tinyJson 64 0x31

example : tinyJson.toList[64]? = some 0x30 ∧ tinyJsonRows[19]? = some (.number, 64, 65) := by
  decide +kernel
example : digitEdit.length = tinyJson.length ∧
    partitions digitEdit (located tinyJsonRows) = true ∧
    serialize? digitEdit (located tinyJsonRows) = some digitEdit ∧
    readerRows .rfc8259 digitEdit = some tinyJsonRows := by decide +kernel
example : cstRope.toList ≠ digitEdit.toList := by decide +kernel
-- The same edit as a leaf: one width, another value; the ropes no longer hold the same bytes.
def leaf19Edit : KBytes := .leaf leaf19.len (leaf19.read 0 leaf19.len + 1)
example : leaf19.len = 1 ∧ (leaf19 ++ leaf20).sameBytes 65536 (leaf19Edit ++ leaf20) = false := by
  decide +kernel
-- A same-width edit that breaks syntax: the comma at byte 27 becomes a space.
example : tinyJsonRows[5]? = some (.comma, 27, 28) ∧
    partitions (setByte tinyJson 27 0x20) (located tinyJsonRows) = true ∧
    readerRows .rfc8259 (setByte tinyJson 27 0x20) ≠ some tinyJsonRows := by decide +kernel

end Silmaril.Formats.JsonWire.Manifest.Examples
