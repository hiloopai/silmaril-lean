module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
import Silmaril.Formats.Sqlite.Record.Defs
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Tree.Defs
public meta import Silmaril.Formats.Sqlite.Record.Defs

/-!
# Whole-tree b-tree wire assembly regression checks

These checks use the pinned stock-SQLite fixtures already carried by the
integrity suite.  They exercise whole-tree assembly for rowid-table trees,
secondary index trees, WITHOUT ROWID primary index trees, and real overflow
chains.  The comparisons are deliberately physical/logical-entry checks only:
raw page parsing and reachability are not treated as a full integrity verdict,
and index/WITHOUT ROWID order is compared only after decoding these known
fixture records with an explicit fixture-level key projection.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Silmaril.Formats.Sqlite.BTree.Wire.Tree.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire.Tree

def tableIndexFile : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/table-index.db"⟩
def spilledIndexFile : Bytes := ⟨include_bytes "../../../Integrity/Interior/data/spilled-index.db"⟩
def withoutRowidFile : Bytes :=
  ⟨include_bytes "../../../Integrity/WithoutRowid/PrimaryIndex/data/multipage.db"⟩
def withoutRowidOverflowFile : Bytes :=
  ⟨include_bytes "../../../Integrity/WithoutRowid/PrimaryIndex/data/overflow.db"⟩

def assembly? (bytes : Bytes) (root : Nat) : Option Assembly :=
  match assembleBytes bytes root with
  | .ok assembly => some assembly
  | .error _ => none

def treePages? (bytes : Bytes) (root : Nat) : Option (List Nat) := do
  let assembly ← assembly? bytes root
  pure assembly.tree.pages

def entryCount? (bytes : Bytes) (root : Nat) : Option Nat := do
  let assembly ← assembly? bytes root
  pure assembly.entries.length

def tableRowids? (bytes : Bytes) (root : Nat) : Option (List Int) := do
  let assembly ← assembly? bytes root
  pure <| assembly.entries.filterMap (fun entry =>
    match entry with
    | .tableRow rowid _ => some rowid.toInt
    | _ => none)

def indexPayloads? (bytes : Bytes) (root : Nat) : Option (List (List UInt8)) := do
  let assembly ← assembly? bytes root
  pure <| assembly.entries.filterMap (fun entry =>
    match entry with
    | .indexRecord payload => some payload
    | _ => none)

def valueKey? : Value → Option String
  | .null => some "null"
  | .integer value => some s!"i{value}"
  | .real _ => some "real"
  | .text value => some s!"t{value}"
  | .blob value => some s!"b{value.length}"

def recordKeys? (payload : List UInt8) : Option (List String) := do
  let parsed ← Record.parse? (File.View.ofBytes ⟨ByteArray.mk payload.toArray⟩)
  let values ← parsed.values? .utf8
  values.toList.mapM valueKey?

def indexKeys? (bytes : Bytes) (root : Nat) : Option (List (List String)) := do
  let payloads ← indexPayloads? bytes root
  payloads.mapM recordKeys?

def overflowClaimCount? (bytes : Bytes) (root : Nat) : Option Nat := do
  let assembly ← assembly? bytes root
  pure assembly.overflowClaims.length

def overflowPageCount? (bytes : Bytes) (root : Nat) : Option Nat := do
  let assembly ← assembly? bytes root
  pure <| (assembly.overflowClaims.map (·.pages.length)).foldl (· + ·) 0

def strictSortedInt : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictSortedInt (b :: rest)

/-! ## Multipage rowid table and secondary index -/

#guard treePages? tableIndexFile 2 == some [2, 6, 7, 8, 10, 13, 15, 17, 19]
#guard entryCount? tableIndexFile 2 == some 407
#guard (tableRowids? tableIndexFile 2).map List.length == some 400
#guard (tableRowids? tableIndexFile 2).map (·.take 10) == some [1,2,3,4,5,6,7,8,9,10]
#guard (tableRowids? tableIndexFile 2).map (fun rows => rows.reverse.take 5) == some [400,399,398,397,396]
#guard (tableRowids? tableIndexFile 2).map strictSortedInt == some true

#guard treePages? tableIndexFile 3 == some [3, 4, 5, 9, 11, 12, 14, 16, 18]
#guard entryCount? tableIndexFile 3 == some 400
#guard (indexKeys? tableIndexFile 3).map (·.take 10) == some [
  ["i1", "i244"], ["i5", "i211"], ["i9", "i178"], ["i13", "i145"], ["i14", "i389"],
  ["i17", "i112"], ["i18", "i356"], ["i21", "i79"], ["i22", "i323"], ["i25", "i46"]]
#guard overflowClaimCount? tableIndexFile 3 == some 0

/-! ## WITHOUT ROWID primary trees are assembled as index trees -/

#guard treePages? withoutRowidFile 2 == some [2, 3, 4, 5, 6, 7, 8, 9, 10]
#guard entryCount? withoutRowidFile 2 == some 220
#guard (indexKeys? withoutRowidFile 2).map (·.take 10) == some [
  ["i0", "i1", "trow-001"], ["i0", "i2", "trow-002"], ["i0", "i3", "trow-003"],
  ["i0", "i4", "trow-004"], ["i0", "i5", "trow-005"], ["i0", "i6", "trow-006"],
  ["i0", "i7", "trow-007"], ["i0", "i8", "trow-008"], ["i0", "i9", "trow-009"],
  ["i1", "i0", "trow-010"]]

/-! ## Real overflow chains are validated and emitted as ownership claims -/

#guard treePages? spilledIndexFile 3 == some [3, 19, 20, 35, 51, 65, 80]
#guard entryCount? spilledIndexFile 3 == some 60
#guard overflowClaimCount? spilledIndexFile 3 == some 60
#guard overflowPageCount? spilledIndexFile 3 == some 60

#guard treePages? withoutRowidOverflowFile 2 == some [2, 25, 26, 49, 68]
#guard entryCount? withoutRowidOverflowFile 2 == some 36
#guard overflowClaimCount? withoutRowidOverflowFile 2 == some 36
#guard overflowPageCount? withoutRowidOverflowFile 2 == some 77

/-! ## Limits apply to overflow pages as well as b-tree pages -/

private def failure? (bytes : Bytes) (limits : Limits) : Option Error :=
  match assembleBytes bytes 3 limits with
  | .ok _ => none
  | .error why => some why

#guard failure? spilledIndexFile { maxPages := 67, maxOverflowPages := 60 } == none
#guard failure? spilledIndexFile { maxPages := 66 } == some (.limit .pageLimit)
#guard failure? spilledIndexFile { maxDepth := 0 } == some (.limit (.depth 3))

-- Clear the first overflow link of an interior cell. A depleted budget
-- must stop the reader before it tries to follow the invalid link.
private def brokenLink? : Option Bytes := do
  let page ← readDatabasePage? spilledIndexFile 3
  let cell ← page.cells.head?
  let payload ← cell.payload?
  let link ← payload.overflowPointerSpan?
  let mut bytes := spilledIndexFile.data
  for i in [:4] do
    bytes := bytes.set! (2 * 512 + link.start + i) 0
  return ⟨bytes⟩

#guard brokenLink?.bind (failure? · {}) == some (.structural (.overflowChain 3))
#guard brokenLink?.bind (failure? · { maxOverflowPages := 0 }) ==
  some (.limit (.overflowPages 3))
#guard brokenLink?.bind (failure? · { maxPages := 1 }) == some (.limit .pageLimit)

end Silmaril.Formats.Sqlite.BTree.Wire.Tree.Checks
