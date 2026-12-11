module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.BTree.Wire.Thms
meta import Silmaril.Data.IncludeBytes
public meta import Silmaril.Formats.Sqlite.BTree.Wire.Thms

/-!
# SQLite b-tree wire-view regression checks

The fixtures are pinned stock-SQLite databases already carried by the integrity
suite.  These checks exercise page-local structural framing for all four b-tree
page kinds, multi-page rowid table and index trees, WITHOUT ROWID primary index
trees, page-one's 100-byte b-tree origin, and spilled index payload framing.
They do not assert whole-tree ownership or row materialization. -/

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

def imageSummary? (bytes : Bytes) : Option (Nat × Nat × Nat) := do
  let image ← File.parse? bytes
  pure (image.header.pageSize, image.header.usableSize, image.pageCount)

def page? (bytes : Bytes) (number : Nat) : Option PageView := readDatabasePage? bytes number

def kind? (bytes : Bytes) (number : Nat) : Option PageKind := do
  let view ← page? bytes number
  pure view.kind

def pointerOrigin? (bytes : Bytes) (number : Nat) : Option Nat := do
  let view ← page? bytes number
  pure view.pointerArraySpan.start

def cellCount? (bytes : Bytes) (number : Nat) : Option Nat := do
  let view ← page? bytes number
  pure view.cells.length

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

#guard imageSummary? tableIndexFile == some (512, 512, 19)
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

#guard imageSummary? withoutRowidFile == some (512, 512, 10)
#guard kind? withoutRowidFile 2 == some .indexInterior
#guard kind? withoutRowidFile 3 == some .indexLeaf
#guard cellCount? withoutRowidFile 2 == some 7
#guard allSpansCoherent? withoutRowidFile 2 == some true

/-! ## Spilled index payloads use the shared overflow split, page-locally -/

#guard imageSummary? spilledIndexFile == some (512, 512, 89)
#guard kind? spilledIndexFile 3 == some .indexInterior
#guard kind? spilledIndexFile 19 == some .indexLeaf
#guard hasSpilledPayload? spilledIndexFile 3 == some true
#guard hasSpilledPayload? spilledIndexFile 19 == some true

#guard imageSummary? withoutRowidOverflowFile == some (512, 512, 83)
#guard kind? withoutRowidOverflowFile 2 == some .indexInterior
#guard hasSpilledPayload? withoutRowidOverflowFile 2 == some true

/-! ## Geometry helpers cover SQLite's 65536-byte page encoding -/

#guard File.validPageSize 65536
#guard Integrity.pageSizeOfField 1 == 65536
#guard Integrity.contentStartOfField 0 == 65536

/-! ## Page-local reserved bytes and the zero content-start field -/

private def emptyLeaf (usable reserve : Nat) : File.View :=
  let header : Array UInt8 := #[13, 0, 0, 0, 0, UInt8.ofNat (usable / 256), UInt8.ofNat usable, 0]
  let bytes := header ++ Array.replicate (usable - 8) 0 ++ Array.replicate reserve 165
  File.View.ofBytes ⟨ByteArray.mk bytes⟩

#guard (readPage? (emptyLeaf 65536 0) 65536 2).map (·.header.contentStart) == some 65536
#guard (readPage? (emptyLeaf 496 16) 496 2).map
  (fun p => (p.reservedTail.length, p.reservedTail.get? 15)) == some (16, some 165)
#guard (readPage? (emptyLeaf 496 16) 513 2).isNone
-- The last header byte is present in the backing page but outside the usable prefix.
#guard (readPage? (emptyLeaf 496 16) 7 2).isNone

end Silmaril.Formats.Sqlite.BTree.Wire.Checks
