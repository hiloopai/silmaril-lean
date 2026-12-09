module
public import Silmaril.Formats.Sqlite.Integrity.Tree.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Silmaril.Formats.Sqlite.Record.Defs

/-! # WITHOUT ROWID primary-table index b-tree scan

SQLite stores a `WITHOUT ROWID` table in an index b-tree: both leaf cells and
interior cells carry record payloads, and either form may spill to overflow
pages.  This module is the storage-lane cursor for that shape.  It reuses the
landed header/page view, interior-page and overflow payload readers, admits
only clean immutable main-database images, and returns a checked in-order stream
of records for a single root page.

The cursor deliberately does **not** certify SQLite key order.  SQLite record
comparison depends on serial type, affinity, collation, sort direction and text
encoding.  Until a comparator covers the admitted catalog domain, `scan?` only
certifies that the reachable pages form a bounded, uniquely-owned index b-tree
whose payload records can be reconstructed.  Downstream catalog admission must
therefore decide explicitly whether order-sensitive uses are supported.

The stream contract at the end records the adapter boundary for catalog follow
-up: identity is an explicit primary-key tuple, and declared-column order is kept
separate from the physical record order stored in the b-tree payload. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

/-! ## Scope -/

/-- Header gates for a clean immutable main database image.  The shared
`Tree.Scope` supplies: header bytes, geometry, authoritative page count,
rollback-journal format, no auto-vacuum and no lock-byte page.  This lane also
requires UTF-8 records and an empty freelist; WAL, pointer-map and recovery
state are intentionally outside scope. -/
structure Scope (file : Bytes) (header : Header) : Prop where
  tree : Tree.Scope file header
  encoding : header.encoding = 1
  freelist : header.freelistTrunk = 0 ∧ header.freelistCount = 0

instance (file : Bytes) (header : Header) : Decidable (Scope file header) :=
  decidable_of_iff (Tree.Scope file header ∧ header.encoding = 1 ∧
      header.freelistTrunk = 0 ∧ header.freelistCount = 0)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.tree, h.encoding, h.freelist.1, h.freelist.2⟩⟩

/-! ## Decoded index pages -/

/-- Where a record payload was stored. -/
inductive Origin where
  | leaf
  | interior
  deriving DecidableEq

/-- A payload-bearing index cell after following any overflow chain.  `stop` is
the page offset just past SQLite's on-page cell bytes, including the four-byte
minimum cell-size padding used by b-tree pages. -/
structure Cell where
  page : Nat
  origin : Origin
  offset : Nat
  payloadLength : Nat
  payload : Overflow.Payload
  record : List Value
  deriving DecidableEq

namespace Cell

/-- Page offset just past the padded on-page cell extent. -/
def stop (cell : Cell) : Nat := max (cell.offset + 4) cell.payload.stop

/-- The padded on-page cell size. -/
def size (cell : Cell) : Nat := cell.stop - cell.offset

/-- Overflow pages consumed by this cell. -/
def overflowPages (cell : Cell) : List Nat := cell.payload.pages

/-- Header-size check for the record payload, matching the part of
`checkTreePage` that is independent of schema interpretation. -/
def HeaderSizeOk (cell : Cell) : Prop := ∀ first ∈ cell.payload.bytes.head?, 2 ≤ first.toNat

instance (cell : Cell) : Decidable cell.HeaderSizeOk := by
  unfold HeaderSizeOk; infer_instance

end Cell

/-- Two cells on the same page share no on-page byte. -/
def CellsDisjoint (a b : Cell) : Prop := a.stop ≤ b.offset ∨ b.stop ≤ a.offset

instance (a b : Cell) : Decidable (CellsDisjoint a b) := by
  unfold CellsDisjoint; infer_instance

/-- A decoded index leaf page. -/
structure LeafPage where
  firstFreeblock : Nat
  contentStartField : Nat
  fragmented : Nat
  cells : List Cell
  reservedTail : List UInt8
  deriving DecidableEq

namespace LeafPage

def contentStart (page : LeafPage) : Nat := contentStartOfField page.contentStartField

def pointerEnd (number : Nat) (page : LeafPage) : Nat := headerOffset number + 8 + 2 * page.cells.length

/-- Per-page checks for clean index leaves, with overflow-aware cell extents. -/
structure Valid (usable number : Nat) (page : LeafPage) : Prop where
  pointers : page.pointerEnd number ≤ page.contentStart
  content : page.contentStart ≤ usable
  inside : ∀ cell ∈ page.cells, page.contentStart ≤ cell.offset ∧ cell.stop ≤ usable
  disjoint : page.cells.Pairwise CellsDisjoint
  headers : ∀ cell ∈ page.cells, cell.HeaderSizeOk
  records : ∀ cell ∈ page.cells, cell.record ≠ []

instance (usable number : Nat) (page : LeafPage) : Decidable (page.Valid usable number) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩,
      fun h => ⟨h.pointers, h.content, h.inside, h.disjoint, h.headers, h.records⟩⟩

end LeafPage

/-- A decoded index interior page together with the payload record of each
interior cell.  The child pointers and raw cells live in `node`; `cells` is in
that same cell order. -/
structure InteriorPage where
  node : Interior.Node
  cells : List Cell
  deriving DecidableEq

namespace InteriorPage

/-- Per-page checks for clean index interiors, with overflow-aware cell extents.
`Interior.Node.Bounded` supplies pointer-array, content-start, cell-offset and
child-range checks; spilled payload extents are checked through `cells`. -/
structure Valid (usable pageCount number : Nat) (page : InteriorPage) : Prop where
  index : page.node.kind = .index
  cellsLength : page.cells.length = page.node.cells.length
  bounded : page.node.Bounded usable pageCount number
  inside : ∀ cell ∈ page.cells,
    contentStartOfField page.node.contentStartField ≤ cell.offset ∧ cell.stop ≤ usable
  disjoint : page.cells.Pairwise CellsDisjoint
  headers : ∀ cell ∈ page.cells, cell.HeaderSizeOk
  records : ∀ cell ∈ page.cells, cell.record ≠ []

instance (usable pageCount number : Nat) (page : InteriorPage) :
    Decidable (page.Valid usable pageCount number) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩,
      fun h => ⟨h.index, h.cellsLength, h.bounded, h.inside, h.disjoint, h.headers, h.records⟩⟩

end InteriorPage

/-- A page of a WITHOUT ROWID primary table: an index leaf or index interior. -/
inductive Page where
  | idxLeaf (leaf : LeafPage)
  | idxInterior (page : InteriorPage)
  deriving DecidableEq

namespace Page

/-- Per-page validity. -/
def Valid (header : Header) (number : Nat) : Page → Prop
  | .idxLeaf leaf => leaf.Valid header.usableSize number
  | .idxInterior page => page.Valid header.usableSize header.pageCount number

instance (header : Header) (number : Nat) (page : Page) : Decidable (page.Valid header number) := by
  cases page <;> unfold Valid <;> infer_instance

/-- Payload cells in page order. -/
def cells : Page → List Cell
  | .idxLeaf leaf => leaf.cells
  | .idxInterior page => page.cells

end Page

/-! ## Reading cells and pages -/

/-- The database geometry used by the shared overflow reader. -/
def geometry (header : Header) : Overflow.Geometry := Overflow.Geometry.ofHeader header

/-- Decode one payload-bearing cell, following overflow and decoding the record
as UTF-8. -/
def readCell? (file : Bytes) (g : Overflow.Geometry) (usable : File.View) (pageNumber : Nat)
    (origin : Origin) (form : Overflow.CellForm) (offset : Nat) : Option Cell := do
  let (length, payloadAt) ← Overflow.payloadSite? usable form offset
  if decide (Overflow.Supported g length) then
    let payload ← Overflow.readPayload? (fileView file) g usable form.kind payloadAt length
    let values ← Record.decode? .utf8 ⟨⟨payload.bytes.toArray⟩⟩
    some ⟨pageNumber, origin, offset, length, payload, values.toList⟩
  else none

/-- Read an index leaf page (type 10). -/
def readLeaf? (file : Bytes) (header : Header) (number : Nat) : Option LeafPage := do
  let page ← pageView? file header number
  let usable ← page.sub? 0 header.usableSize
  let typeByte ← usable.get? (headerOffset number)
  if typeByte.toNat = LeafKind.index.typeByte then
    let firstFreeblock ← usable.be? (headerOffset number + 1) 2
    let count ← usable.be? (headerOffset number + 3) 2
    let contentStartField ← usable.be? (headerOffset number + 5) 2
    let fragmented ← usable.be? (headerOffset number + 7) 1
    let offsets ← (List.range count).mapM fun i => usable.be? (headerOffset number + 8 + 2 * i) 2
    let cells ← offsets.mapM (readCell? file (geometry header) usable number .leaf .indexLeaf)
    let reservedTail := (List.range' header.usableSize (page.length - header.usableSize)).filterMap page.get?
    some ⟨firstFreeblock, contentStartField, fragmented, cells, reservedTail⟩
  else none

/-- Read an index interior page (type 2), including the payload record of each
interior cell. -/
def readInterior? (file : Bytes) (header : Header) (number : Nat) : Option InteriorPage := do
  let page ← pageView? file header number
  let usable ← page.sub? 0 header.usableSize
  let node ← Interior.read? page header.usableSize number
  if node.kind = .index then
    let cells ← node.cells.mapM fun cell =>
      readCell? file (geometry header) usable number .interior .indexInterior cell.offset
    some ⟨node, cells⟩
  else none

/-- Read a page as an index b-tree page. -/
def readPage? (file : Bytes) (header : Header) (number : Nat) : Option Page := do
  let page ← pageView? file header number
  let usable ← page.sub? 0 header.usableSize
  let typeByte ← usable.get? (headerOffset number)
  if typeByte.toNat = LeafKind.index.typeByte then
    Page.idxLeaf <$> readLeaf? file header number
  else if typeByte.toNat = LeafKind.index.interiorTypeByte then
    Page.idxInterior <$> readInterior? file header number
  else none

/-! ## Trees and streams -/

/-- A decoded index b-tree. -/
inductive BTree where
  | idxLeaf (number : Nat) (leaf : LeafPage)
  | idxNode (number : Nat) (page : InteriorPage) (children : List BTree)

namespace BTree

def number : BTree → Nat
  | .idxLeaf number _ => number
  | .idxNode number _ _ => number

mutual
/-- Pages in preorder. -/
def nodes : BTree → List (Nat × Page)
  | .idxLeaf number leaf => [(number, .idxLeaf leaf)]
  | .idxNode number page children => (number, .idxInterior page) :: nodesAll children
/-- Pages in preorder, for a forest. -/
def nodesAll : List BTree → List (Nat × Page)
  | [] => []
  | tree :: trees => nodes tree ++ nodesAll trees
end

def pages (tree : BTree) : List Nat := (tree.nodes).map (·.1)

def cells (tree : BTree) : List Cell := (tree.nodes).flatMap (fun entry => entry.2.cells)

def overflowPages (tree : BTree) : List Nat := tree.cells.flatMap Cell.overflowPages

def claimedPages (tree : BTree) : List Nat := tree.pages ++ tree.overflowPages

mutual
/-- In-order records.  Interior payload records are emitted between their left
and right child subtrees, as SQLite stores index separators. -/
def records : BTree → List Cell
  | .idxLeaf _ leaf => leaf.cells
  | .idxNode _ page children => interleaveCells page.cells children
/-- Interleave child streams and interior-cell payloads. -/
def interleaveCells : List Cell → List BTree → List Cell
  | [], [right] => records right
  | cell :: cells, left :: rest => records left ++ [cell] ++ interleaveCells cells rest
  | _, children => (children.map records).flatten
end

/-- Every decoded page passes its local checks. -/
def PagesValid (header : Header) (tree : BTree) : Prop :=
  ∀ entry ∈ tree.nodes, entry.2.Valid header entry.1

instance (header : Header) (tree : BTree) : Decidable (tree.PagesValid header) := by
  unfold PagesValid; infer_instance

/-- B-tree and overflow ownership for this root: every claimed page is in range
and appears once.  This is local to the root; it does not claim that unmentioned
pages in the database are unused. -/
def OwnsClaimed (header : Header) (tree : BTree) : Prop :=
  tree.claimedPages.Nodup ∧ ∀ number ∈ tree.claimedPages, 1 ≤ number ∧ number ≤ header.pageCount

instance (header : Header) (tree : BTree) : Decidable (tree.OwnsClaimed header) := by
  unfold OwnsClaimed; infer_instance

/-- Structural and resource checks after a tree has been built. -/
def Valid (header : Header) (tree : BTree) : Prop :=
  tree.pages.Nodup ∧ tree.PagesValid header ∧ tree.OwnsClaimed header

instance (header : Header) (tree : BTree) : Decidable (tree.Valid header) := by
  unfold Valid; infer_instance

end BTree

/-- The height of the tree below `number`, following leftmost children, within
`fuel` levels. -/
def leftHeight? (file : Bytes) (header : Header) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, number =>
    match readPage? file header number with
    | some (Page.idxLeaf _) => some 0
    | some (Page.idxInterior page) =>
      match page.node.children.head? with
      | some child => (leftHeight? file header fuel child).map (· + 1)
      | none => none
    | none => none

/-- Build subtrees in order, threading the page budget. -/
def buildAll (build : Nat → Nat → Option (BTree × Nat)) :
    Nat → List Nat → Option (List BTree × Nat)
  | budget, [] => some ([], budget)
  | budget, number :: numbers =>
    match build budget number with
    | none => none
    | some (tree, budget) =>
      match buildAll build budget numbers with
      | none => none
      | some (trees, budget) => some (tree :: trees, budget)

/-- Build a uniform-depth index b-tree, reading at most `budget` b-tree pages. -/
def build (file : Bytes) (header : Header) : Nat → Nat → Nat → Option (BTree × Nat)
  | _, 0, _ => none
  | height, budget + 1, number =>
    match height, readPage? file header number with
    | 0, some (Page.idxLeaf leaf) => some (BTree.idxLeaf number leaf, budget)
    | height + 1, some (Page.idxInterior page) =>
      match buildAll (build file header height) budget page.node.children with
      | some (children, budget) => some (.idxNode number page children, budget)
      | none => none
    | _, _ => none

/-- One physical record yielded by a checked scan.  `root` is explicit so the
catalog adapter can combine streams from multiple roots without inventing a
rowid. -/
structure PhysicalRecord where
  root : Nat
  page : Nat
  origin : Origin
  cellOffset : Nat
  overflowPages : List Nat
  valuesPhysical : List Value
  deriving DecidableEq

/-- Convert a checked cell into a root-tagged physical record. -/
def Cell.physicalRecord (root : Nat) (cell : Cell) : PhysicalRecord :=
  ⟨root, cell.page, cell.origin, cell.offset, cell.overflowPages, cell.record⟩

/-- A checked root stream: records are in physical in-order traversal.  No key
ordering claim is attached. -/
structure Stream where
  root : Nat
  records : List PhysicalRecord
  claimedPages : List Nat
  deriving DecidableEq

/-- Build the public stream for a checked tree. -/
def streamOf (root : Nat) (tree : BTree) : Stream :=
  ⟨root, tree.records.map (Cell.physicalRecord root), tree.claimedPages⟩

/-- Checked primary-table index scan for one root page. -/
def scan? (file : Bytes) (header : Header) (root : Nat) : Option Stream :=
  if decide (Scope file header) then
    match leftHeight? file header Tree.maxLevels root with
    | none => none
    | some height =>
      match build file header height header.pageCount root with
      | none => none
      | some (tree, _) => if decide (tree.Valid header) then some (streamOf root tree) else none
  else none

/-! ## Catalog follow-up contract -/

/-- Catalog metadata needed to interpret the physical record payload of a
WITHOUT ROWID primary table.  `physicalToDeclared[i] = j` means physical record
slot `i` is declared column `j`; `primaryKeyPhysical` lists the physical slots
that make up the PRIMARY KEY tuple, in declared primary-key order. -/
structure Projection where
  physicalToDeclared : List Nat
  primaryKeyDeclared : List Nat
  primaryKeyPhysical : List Nat
  deriving DecidableEq

namespace Projection

/-- The declared column ordinal for each physical value. -/
def declaredValues (projection : Projection) (valuesPhysical : List Value) : List (Nat × Value) :=
  (projection.physicalToDeclared.zip valuesPhysical)

/-- The explicit WITHOUT ROWID identity tuple.  Failure means the catalog
adapter has not admitted this stream/record shape. -/
def primaryKeyTuple? (projection : Projection) (valuesPhysical : List Value) : Option (List Value) :=
  projection.primaryKeyPhysical.mapM fun i => valuesPhysical[i]?

end Projection

/-- A record after catalog projection.  The primary key is explicit and is not
an `Int64` rowid alias.  `declaredValues` keeps declared-column order separate
from the physical payload order. -/
structure IdentifiedRecord where
  root : Nat
  page : Nat
  origin : Origin
  cellOffset : Nat
  overflowPages : List Nat
  valuesPhysical : List Value
  declaredValues : List (Nat × Value)
  primaryKey : List Value
  deriving DecidableEq

/-- Attach catalog metadata to one physical record. -/
def identify? (projection : Projection) (record : PhysicalRecord) : Option IdentifiedRecord := do
  let primaryKey ← projection.primaryKeyTuple? record.valuesPhysical
  some {
    root := record.root
    page := record.page
    origin := record.origin
    cellOffset := record.cellOffset
    overflowPages := record.overflowPages
    valuesPhysical := record.valuesPhysical
    declaredValues := projection.declaredValues record.valuesPhysical
    primaryKey := primaryKey }

/-- Attach catalog metadata to a complete stream. -/
def identifyStream? (projection : Projection) (stream : Stream) : Option (List IdentifiedRecord) :=
  stream.records.mapM (identify? projection)

end Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex
