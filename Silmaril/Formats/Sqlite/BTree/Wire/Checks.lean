module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Thms

/-!
# SQLite b-tree wire-view regression checks

The fixtures are pinned stock-SQLite databases.  Most are shared with the
integrity suite; this directory additionally carries actual SQLite-produced
page-size/reserve fixtures so 65536-byte page handling and unusual reserved-tail
handling are tested on database images, not only arithmetic helpers.

These checks exercise page-local structural framing for all four b-tree page
kinds, multi-page rowid table and index trees, WITHOUT ROWID primary index
trees, page-one's 100-byte b-tree origin, spilled index payload framing,
65536-byte page images, and nonzero reserved bytes.  They do not assert
whole-tree ownership or row materialization. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Silmaril.Formats.Sqlite.BTree.Wire.Checks

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.BTree.Wire

def tableIndexFile : Bytes := ⟨include_bytes "../../Integrity/Interior/data/table-index.db"⟩
def spilledIndexFile : Bytes := ⟨include_bytes "../../Integrity/Interior/data/spilled-index.db"⟩
def withoutRowidFile : Bytes :=
  ⟨include_bytes "../../Integrity/WithoutRowid/PrimaryIndex/data/multipage.db"⟩
def withoutRowidOverflowFile : Bytes :=
  ⟨include_bytes "../../Integrity/WithoutRowid/PrimaryIndex/data/overflow.db"⟩
def page65536File : Bytes := ⟨include_bytes "data/page65536.db"⟩
def reserve32File : Bytes := ⟨include_bytes "data/reserve32.db"⟩

def imageSummary? (bytes : Bytes) : Option (Nat × Nat × Nat × Nat) := do
  let image ← File.parse? bytes
  pure (image.header.pageSize, image.header.usableSize, image.header.reserved, image.pageCount)

def page? (bytes : Bytes) (number : Nat) : Option PageView := readDatabasePage? bytes number

def kind? (bytes : Bytes) (number : Nat) : Option BtreePageKind := do
  let view ← page? bytes number
  pure view.kind

def pointerOrigin? (bytes : Bytes) (number : Nat) : Option Nat := do
  let view ← page? bytes number
  pure view.pointerArraySpan.start

def cellCount? (bytes : Bytes) (number : Nat) : Option Nat := do
  let view ← page? bytes number
  pure view.cells.length

def reservedTailLength? (bytes : Bytes) (number : Nat) : Option Nat := do
  let view ← page? bytes number
  pure view.reservedTail.length

def hasSpilledPayload? (bytes : Bytes) (number : Nat) : Option Bool := do
  let view ← page? bytes number
  pure <| view.cells.any fun cell =>
    match cell.payload? with
    | some payload => payload.firstOverflow?.isSome
    | none => false

def allSpansCoherent? (bytes : Bytes) (number : Nat) : Option Bool := do
  let view ← page? bytes number
  pure view.coherentOk

/-! ## Stock multi-page rowid table plus secondary index (`table-index.db`) -/

#guard imageSummary? tableIndexFile == some (512, 512, 0, 19)
-- Page 1 is the schema table leaf; its b-tree header starts at byte 100.
#guard kind? tableIndexFile 1 == some .tableLeaf
#guard pointerOrigin? tableIndexFile 1 == some 108
-- The user table root is a table interior page; the secondary index root is an index interior page.
#guard kind? tableIndexFile 2 == some .tableInterior
#guard kind? tableIndexFile 3 == some .indexInterior
-- Representative leaves for both tree families.
#guard kind? tableIndexFile 4 == some .indexLeaf
#guard kind? tableIndexFile 6 == some .tableLeaf
#guard allSpansCoherent? tableIndexFile 2 == some true
#guard allSpansCoherent? tableIndexFile 3 == some true

/-! ## WITHOUT ROWID primary key trees are index b-trees at the wire layer -/

#guard imageSummary? withoutRowidFile == some (512, 512, 0, 10)
#guard kind? withoutRowidFile 2 == some .indexInterior
#guard kind? withoutRowidFile 3 == some .indexLeaf
#guard cellCount? withoutRowidFile 2 == some 7
#guard allSpansCoherent? withoutRowidFile 2 == some true

/-! ## Spilled index payloads use the shared overflow split, page-locally -/

#guard imageSummary? spilledIndexFile == some (512, 512, 0, 89)
#guard kind? spilledIndexFile 3 == some .indexInterior
#guard kind? spilledIndexFile 19 == some .indexLeaf
#guard hasSpilledPayload? spilledIndexFile 3 == some true
#guard hasSpilledPayload? spilledIndexFile 19 == some true

#guard imageSummary? withoutRowidOverflowFile == some (512, 512, 0, 83)
#guard kind? withoutRowidOverflowFile 2 == some .indexInterior
#guard hasSpilledPayload? withoutRowidOverflowFile 2 == some true

/-! ## Actual SQLite images for 65536-byte pages and nonzero reserved tails -/

#guard imageSummary? page65536File == some (65536, 65536, 0, 2)
#guard kind? page65536File 1 == some .tableLeaf
#guard kind? page65536File 2 == some .tableLeaf
#guard pointerOrigin? page65536File 1 == some 108
#guard allSpansCoherent? page65536File 2 == some true

#guard imageSummary? reserve32File == some (512, 480, 32, 2)
#guard kind? reserve32File 1 == some .tableLeaf
#guard kind? reserve32File 2 == some .tableLeaf
#guard reservedTailLength? reserve32File 1 == some 32
#guard reservedTailLength? reserve32File 2 == some 32
#guard allSpansCoherent? reserve32File 2 == some true

end Silmaril.Formats.Sqlite.BTree.Wire.Checks
