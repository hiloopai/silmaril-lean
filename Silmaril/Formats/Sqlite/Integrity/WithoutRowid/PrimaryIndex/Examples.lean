module
import Silmaril.Data.IncludeBytes
public import Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Defs

/-! # WITHOUT ROWID primary-index scan fixtures

The databases in `data/` were written by the repository-pinned SQLite 3.54.1
shell through ordinary SQL only; `data/README.md` records the hashes and the
regeneration script.  These checks exercise true composite PRIMARY KEY
`WITHOUT ROWID` tables, physical order differing from declared order, multi-page
index b-trees with interior payload records, overflow chains from leaf and
interior cells, and refusal on malformed/resource-bounded inputs.

The checks are evaluated regressions (`#guard`).  They do not add a key-order
certificate; the scanner intentionally exposes records in physical traversal
order only. -/
namespace Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Examples

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex

def compositeFile : Bytes := ⟨include_bytes "data/composite.db"⟩
def reorderedFile : Bytes := ⟨include_bytes "data/reordered.db"⟩
def multipageFile : Bytes := ⟨include_bytes "data/multipage.db"⟩
def overflowFile : Bytes := ⟨include_bytes "data/overflow.db"⟩

def headerOf (file : Bytes) : Header :=
  (decodeHeader? file).getD ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def stream? (file : Bytes) : Option Stream := scan? file (headerOf file) 2

def physicalValues (file : Bytes) : Option (List (List Value)) :=
  (stream? file).map fun stream => stream.records.map (·.valuesPhysical)

def origins (file : Bytes) : Option (List Origin) :=
  (stream? file).map fun stream => stream.records.map (·.origin)

def overflowCounts (file : Bytes) : Option (List Nat) :=
  (stream? file).map fun stream => stream.records.map (·.overflowPages.length)

/-! ## True composite PRIMARY KEY WITHOUT ROWID -/

#guard (headerOf compositeFile).pageSize == 512
#guard (headerOf compositeFile).pageCount == 2
#guard (stream? compositeFile).map (·.claimedPages) == some [2]
#guard physicalValues compositeFile == some [
  [.integer 1, .integer 1, .text "one-one"],
  [.integer 1, .integer 2, .text "one-two"],
  [.integer 2, .integer 1, .text "two-one"],
  [.integer 3, .integer 5, .text "three-five"]]

/-! ## Reordered PRIMARY KEY fields and projection contract -/

/-- Declared columns are `(c, a, b, d)`, while the WITHOUT ROWID payload stores
PRIMARY KEY `(b, a)` first, then the remaining declared columns. -/
def reorderedProjection : Projection :=
  ⟨[2, 1, 0, 3], [2, 1], [0, 1]⟩

#guard physicalValues reorderedFile == some [
  [.integer 1, .integer 12, .text "c12", .integer 902],
  [.integer 2, .integer 11, .text "c11", .integer 901],
  [.integer 2, .integer 13, .text "c13", .integer 903],
  [.integer 3, .integer 14, .text "c14", .integer 904]]
def identifiedSummary : Option (List (List Value × List Nat)) :=
  ((stream? reorderedFile).bind (identifyStream? reorderedProjection ·)).map fun rows =>
    rows.map fun row => (row.primaryKey, row.declaredValues.map Prod.fst)

#guard identifiedSummary == some [
  ([Value.integer 1, Value.integer 12], [2, 1, 0, 3]),
  ([Value.integer 2, Value.integer 11], [2, 1, 0, 3]),
  ([Value.integer 2, Value.integer 13], [2, 1, 0, 3]),
  ([Value.integer 3, Value.integer 14], [2, 1, 0, 3])]

/-! ## Multiple pages and interior payload records -/

#guard (headerOf multipageFile).pageCount == 10
#guard (stream? multipageFile).map (fun stream => stream.records.length) == some 220
#guard (stream? multipageFile).map (fun stream => stream.records.countP (fun r => r.origin == .interior)) == some 7
#guard (stream? multipageFile).map (·.claimedPages) == some [2, 3, 4, 5, 6, 7, 8, 9, 10]
#guard (origins multipageFile).map (fun os => os.countP (· == .leaf)) == some 213
#guard (leftHeight? multipageFile (headerOf multipageFile) Tree.maxLevels 2) == some 1

/-! ## Overflow from leaves and interior cells -/

#guard (headerOf overflowFile).pageCount == 83
#guard (stream? overflowFile).map (fun stream => stream.records.length) == some 36
#guard (stream? overflowFile).map (fun stream => stream.records.countP (fun r => r.origin == .interior)) == some 3
-- Every record spills; the three interior records each consume two overflow pages.
#guard (overflowCounts overflowFile).map (·.all (· > 0)) == some true
#guard (stream? overflowFile).map (fun stream =>
    (stream.records.filter (fun r => r.origin == .interior)).map (·.overflowPages.length)) ==
  some [2, 2, 2]
#guard (stream? overflowFile).map (fun stream => decide stream.claimedPages.Nodup) == some true
#guard (stream? overflowFile).map (·.claimedPages.length) == some 82

/-! ## Refusal checks -/

def setByte (file : Bytes) (offset : Nat) (byte : UInt8) : Bytes := ⟨file.data.set! offset byte⟩

-- With a one-level fuel bound, the two-level b-tree is resource-refused.
#guard (leftHeight? multipageFile (headerOf multipageFile) 1 2) == none

-- A header page count below a reachable child page is refused.
#guard (scan? multipageFile { headerOf multipageFile with pageCount := 9 } 2) == none

-- Corrupting the root's page-type byte from index-interior (2) to table-leaf
-- (13) is not admitted as this lane.
def badRootType : Bytes := setByte multipageFile 512 13
#guard scan? badRootType (headerOf badRootType) 2 == none

end Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Examples
