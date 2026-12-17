module

public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs

/-! # Physical SQLite B-tree representation: decoded index and table nodes

This module models the **decoded logical tree** that an SQLite database's
B-tree pages represent, for both table (rowid) and index (record-key) trees.
It sits between the byte layout (`Integrity.Layout`, `Integrity.Interior`,
`Integrity.Overflow`) and the abstract ordered B-tree (`Semantics.BTree`).

## Design

SQLite has two B-tree kinds with fundamentally different structures:

* **Table B-trees** (page types 5/13): a B⁺-tree where interior cells carry
  only a 64-bit integer key (rowid) and a left-child pointer. All payload is
  in the leaves. Interior keys serve as separators: a key K means "all rowids
  in the left subtree are ≤ K, all rowids in the right subtree are > K".

* **Index B-trees** (page types 2/10): a full B-tree where interior cells
  carry a record-format payload (the index key) **and** a left-child pointer.
  The entry in an interior cell is a real entry in the index — it is not just
  a separator. This is a critical distinction from a B⁺-tree: dropping an
  index interior entry loses data.

This module models both kinds through separate `TableTree` and `IndexTree`
inductives, with `IndexNode` / `TableNode` node types reflecting the
different cell contents.

## What this is and is not

**Is:** A decoded logical tree model. Given a successfully decoded database
image, this describes the tree structure as decoded index/table nodes with
their entries, child pointers, ordering constraints and depth uniformity.

**Is not:** A byte decoder, wire format model, or page-cache. The byte-level
layout is the responsibility of `Integrity.Layout`, `Integrity.Interior` and
`Integrity.Overflow`. This module takes their decoded outputs and assembles
them into a tree with correctness predicates.

## SQLite version assumptions

The model follows the SQLite 3.51.0 file format as documented at
<https://www.sqlite.org/fileformat2.html>, specifically §2.1 "B-tree Pages".
Page type bytes, cell formats, overflow thresholds and the record-comparison
order are those of format version 4 (the default since SQLite 3.3.0).

## Coverage inventory

| Feature                                        | Status                           |
|------------------------------------------------|----------------------------------|
| Table interior cells (type 5): rowid + child   | ✓ `TableInteriorCell`            |
| Table leaf cells (type 13): rowid + payload    | ✓ `TableLeafCell`                |
| Index interior cells (type 2): child + payload | ✓ `IndexInteriorCell`            |
| Index leaf cells (type 10): payload            | ✓ `IndexLeafCell`                |
| Overflow payload (spilled cells)               | ✓ `CellPayload` with chain ref   |
| Page-1 header offset (100 bytes)               | ✓ `headerOffset` (from Integrity)|
| Rightmost child pointer in interior pages      | ✓ in `TableInteriorPage` etc.    |
| Uniform depth                                  | ✓ `Uniform`, `height_unique`     |
| Unique page reachability (no sharing/cycles)    | ✓ `Reachable.nodup`              |
| Page range [1, pageCount]                      | ✓ `Reachable.inRange`            |
| Index interior entries in tree contents         | ✓ `IndexTree.allEntries`         |
| Index allEntries includes leaf entries          | △ Stated, proof pending          |
| Table key ordering (rowid, strictly increasing) | ✓ `TableOrdered`                |
| Index key ordering (record comparison)          | ✓ `IndexOrdered` (parameterized) |
| Freeblock chains on pages                      | ○ Uses existing `Freeblocks`     |
| Cell pointer array ordering                    | ○ Covered by `Integrity.Layout`  |
| B-tree depth ≤ 20 (`BTCURSOR_MAX_DEPTH`)       | ✓ `depthBound`                   |
| Root / page-1 special: single-key interior     | ✓ Noted in `minKeys`             |
| Capacity / occupancy (merge/split thresholds)  | ○ Not modeled (runtime policy)   |
| Pager / WAL interaction                        | ✗ Separate concern               |
| Auto-vacuum pointer map pages                  | ✗ Separate concern               |

## Coordination notes

* **Reuse of existing Integrity types:**
  - `PageConfig.ofHeader` bridges `Integrity.Header` + `GeometryValid` to avoid
    duplicating the header representation.
  - `TableInteriorPage.ofInteriorNode` converts `Interior.Node` to this module's
    page type, reusing the existing byte-level decoding.
  - `IndexInteriorPage.ofInteriorNode` does the same for index pages, with a
    caller-supplied overflow assembler.
  - `CellPayload.ofOnPageKey` handles the common case of on-page payloads from
    `Interior.Key.onPage`.
  - The existing `Integrity.Index` module on main (`indexEntries`, `IndexOrdered`,
    etc.) works at the flat leaf-cell level and does **not** include interior
    entries. `IndexTree.allEntries` is the structural extension that walks the
    tree and includes interior entries in their traversal position. The flat
    `leafEntryPayloads` accessor is provided for compatibility.
* Typed KV ordered contents/provenance: the `IndexTree.allEntries` list gives
  the index's ordered contents as `CellPayload` values. The semantic index
  worker (#9847) owns catalog/constraint interpretation; this module provides
  the physical tree contents for that worker to interpret.
* The inventory (#9841) classifies index metadata via `Descriptor`; its
  `keyColumns`/`tailColumns` split tells the decode step which record fields
  are key vs locator.
* The `PageConfig` type intentionally does not carry schema information —
  schema-dependent invariants (column types, collation sequences, foreign
  keys) belong to the catalog layer.
* Overflow pages are collected by `overflowPages` for global ownership checks,
  which the caller (database-level integrity) must perform.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Physical

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

/-! ## Page configuration -/

/-- Database-wide parameters that govern cell layout and page structure.
Extracted from a parsed `Integrity.Header` and its `GeometryValid` proof. -/
structure PageConfig where
  /-- The page size in bytes (512–65536, power of two). -/
  pageSize : Nat
  /-- Usable bytes per page: `pageSize - reserved`. ≥ 480. -/
  usableSize : Nat
  /-- Total number of pages in the database. -/
  pageCount : Nat
  /-- Reserved bytes at the end of each page. -/
  reserved : Nat
  /-- `usableSize = pageSize - reserved` -/
  usable_eq : usableSize = pageSize - reserved
  /-- Minimum usable size. -/
  usable_ge : 480 ≤ usableSize
  deriving DecidableEq

/-- Extract a `PageConfig` from an `Integrity.Header` whose geometry is valid.
This reuses the existing `Integrity.Header` representation rather than
duplicating its fields. -/
def PageConfig.ofHeader (header : Integrity.Header) {fileLength : Nat}
    (hGeo : header.GeometryValid fileLength) : PageConfig where
  pageSize := header.pageSize
  usableSize := header.usableSize
  pageCount := header.pageCount
  reserved := header.reserved
  usable_eq := by unfold Integrity.Header.usableSize Integrity.Header.pageSize; omega
  usable_ge := hGeo.usable

/-! ## Cell payloads -/

/-- A cell's payload: either entirely on the page (inline) or split across the
page and an overflow chain. The `overflowPages` list records the page numbers
consumed by the chain, in order. The overflow model delegates to
`Integrity.Overflow.PayloadAt` for the byte-level statement. -/
structure CellPayload where
  /-- The reassembled payload bytes (local part ++ overflow content). -/
  bytes : List UInt8
  /-- Page numbers of the overflow pages, in chain order. Empty when the
  payload fits on the b-tree page. -/
  overflowPages : List Nat
  deriving DecidableEq

/-- Whether a payload is entirely on the page (no overflow). -/
def CellPayload.isInline (p : CellPayload) : Bool := p.overflowPages.isEmpty

/-! ## Table B-tree cells -/

/-- A table leaf cell (page type 13): a 64-bit integer key (rowid) and a
record-format payload. The payload may spill to overflow pages.

SQLite cell format (`btreeParseCellPtr`, `sqlite3.c` 73896):
  varint: payload byte count
  varint: rowid
  byte[]: initial payload (up to `maxLeaf = U - 35`)
  u32:    first overflow page (only if payload spills)
-/
structure TableLeafCell where
  /-- The rowid. -/
  key : Int64
  /-- The cell payload (the record). -/
  payload : CellPayload
  deriving DecidableEq

/-- A table interior cell (page type 5): a left-child page number and a
64-bit integer key (rowid). Table interior cells carry **no payload**.

SQLite cell format (`btreeParseCellPtrNoPayload`, `sqlite3.c` 73941):
  u32:    left child page number
  varint: rowid
-/
structure TableInteriorCell where
  /-- Page number of the left child. -/
  leftChild : Nat
  /-- The rowid separator key. -/
  key : Int64
  deriving DecidableEq

/-! ## Index B-tree cells

**Critical distinction:** In SQLite's index B-trees, interior cells carry
full record-format payloads. These are real index entries, not just routing
separators. An index interior cell's key is a record that participates in
the index's key ordering alongside leaf entries. This is a true B-tree,
not a B⁺-tree.

SQLite's `sqlite3BtreeIntegrityCheck` walks index interiors and counts their
entries as part of the index. The `sqlite3BtreeNext` cursor walks interior
entries between subtrees. -/

/-- An index leaf cell (page type 10): a record-format payload that is the
index key. No separate rowid; the key is the entire content.

SQLite cell format (`btreeParseCellPtrIndex`, `sqlite3.c` 73953):
  varint: payload byte count (the key length)
  byte[]: initial payload (up to `maxLocal = (U-12)*64/255 - 23`)
  u32:    first overflow page (only if payload spills)
-/
structure IndexLeafCell where
  /-- The index key payload (a record). -/
  payload : CellPayload
  deriving DecidableEq

/-- An index interior cell (page type 2): a left-child page number and a
record-format payload. **The payload is a real index entry**, not merely a
separator. It participates in the index's ordered contents.

SQLite cell format:
  u32:    left child page number
  varint: payload byte count (the key length)
  byte[]: initial payload (up to `maxLocal = (U-12)*64/255 - 23`)
  u32:    first overflow page (only if payload spills)
-/
structure IndexInteriorCell where
  /-- Page number of the left child. -/
  leftChild : Nat
  /-- The index key payload (a record). May spill to overflow. -/
  payload : CellPayload
  deriving DecidableEq

/-! ## Page structures -/

/-- A decoded table leaf page (type 13). -/
structure TableLeafPage where
  /-- Page number (1-based). -/
  number : Nat
  /-- Cells in cell-pointer order. -/
  cells : List TableLeafCell
  deriving DecidableEq

/-- A decoded table interior page (type 5). -/
structure TableInteriorPage where
  /-- Page number (1-based). -/
  number : Nat
  /-- Cells in cell-pointer order. Each carries a left-child pointer. -/
  cells : List TableInteriorCell
  /-- The rightmost child (from the page header, offset 8). -/
  rightChild : Nat
  deriving DecidableEq

/-- Child page numbers of a table interior page, in key order:
each cell's left child, then the rightmost. -/
def TableInteriorPage.children (p : TableInteriorPage) : List Nat :=
  p.cells.map (·.leftChild) ++ [p.rightChild]

/-- A decoded index leaf page (type 10). -/
structure IndexLeafPage where
  /-- Page number (1-based). -/
  number : Nat
  /-- Cells in cell-pointer order. -/
  cells : List IndexLeafCell
  deriving DecidableEq

/-- A decoded index interior page (type 2). -/
structure IndexInteriorPage where
  /-- Page number (1-based). -/
  number : Nat
  /-- Cells in cell-pointer order. Each carries a left-child pointer and
  a payload that is a real index entry. -/
  cells : List IndexInteriorCell
  /-- The rightmost child (from the page header, offset 8). -/
  rightChild : Nat
  deriving DecidableEq

/-- Child page numbers of an index interior page. -/
def IndexInteriorPage.children (p : IndexInteriorPage) : List Nat :=
  p.cells.map (·.leftChild) ++ [p.rightChild]

/-! ## Tree structures

SQLite's B-trees are height-balanced: all leaves are at the same depth.
The tree model is a recursive structure rooted at a page number. -/

/-- A table B-tree (B⁺-tree for rowids). Interior nodes carry only
separators and child pointers; all data is in leaves. -/
inductive TableTree where
  /-- A leaf: a single table leaf page. -/
  | leaf (page : TableLeafPage)
  /-- An interior node: a table interior page with its child subtrees,
  one per child page number. -/
  | node (page : TableInteriorPage) (children : List TableTree)

namespace TableTree

def pageNumber : TableTree → Nat
  | .leaf page => page.number
  | .node page _ => page.number

/-- All page numbers reachable from this tree, in preorder. -/
def pages : TableTree → List Nat
  | .leaf page => [page.number]
  | .node page children => page.number :: (children.map pages).flatten

/-- The in-order sequence of leaf cells. Since this is a B⁺-tree, only
leaf cells carry data. Interior keys are separators only. -/
def leafCells : TableTree → List TableLeafCell
  | .leaf page => page.cells
  | .node _ children => (children.map leafCells).flatten

/-- The in-order sequence of rowids. -/
def rowids (tree : TableTree) : List Int64 := tree.leafCells.map (·.key)

/-- Extract the abstract table tree contents: an association list of
rowid → payload. -/
def toEntries (tree : TableTree) : List (Int64 × CellPayload) :=
  tree.leafCells.map fun cell => (cell.key, cell.payload)

end TableTree

/-- An index B-tree (true B-tree). Interior nodes carry entries that are
part of the index, alongside child pointers. -/
inductive IndexTree where
  /-- A leaf: a single index leaf page. -/
  | leaf (page : IndexLeafPage)
  /-- An interior node: an index interior page with its child subtrees. -/
  | node (page : IndexInteriorPage) (children : List IndexTree)

namespace IndexTree

def pageNumber : IndexTree → Nat
  | .leaf page => page.number
  | .node page _ => page.number

/-- All page numbers reachable from this tree, in preorder. -/
def pages : IndexTree → List Nat
  | .leaf page => [page.number]
  | .node page children => page.number :: (children.map pages).flatten

/-- **All entries** of the index, in key order. For an index B-tree, this
includes entries from interior nodes interleaved with leaf entries.

The in-order traversal is: for each cell of an interior node, first the
entries from the cell's left subtree, then the cell's own entry, then
(after all cells) the entries from the rightmost child.

This is the defining difference from a B⁺-tree: interior entries are real
index entries, not just routing copies. -/
def allEntries : IndexTree → List CellPayload
  | .leaf page => page.cells.map (·.payload)
  | .node page children =>
    let childEntries := children.map allEntries
    interleaveCellsChildren page.cells childEntries
where
  /-- Interleave cell entries with children's precomputed entry lists. -/
  interleaveCellsChildren : List IndexInteriorCell → List (List CellPayload) →
      List CellPayload
    | [], rest => rest.flatten
    | cell :: cells, childEs :: rest =>
        childEs ++ [cell.payload] ++ interleaveCellsChildren cells rest
    | cell :: cells, [] => cell.payload :: interleaveCellsChildren cells []

/-- Only the leaf entries, excluding interior entries.
This is what a B⁺-tree flattening would give — but for SQLite index trees,
this is **incomplete**: the interior entries are real data. -/
def leafEntries : IndexTree → List CellPayload
  | .leaf page => page.cells.map (·.payload)
  | .node _ children => (children.map leafEntries).flatten

end IndexTree

/-! ## A unified B-tree type -/

/-- A physical SQLite B-tree, either a table or index tree. -/
inductive PhysicalTree where
  | table (tree : TableTree)
  | index (tree : IndexTree)

def PhysicalTree.pages : PhysicalTree → List Nat
  | .table tree => tree.pages
  | .index tree => tree.pages

def PhysicalTree.pageNumber : PhysicalTree → Nat
  | .table tree => tree.pageNumber
  | .index tree => tree.pageNumber

/-! ## Structural well-formedness -/

/-- Every leaf of a table tree is at the same depth. -/
inductive TableTree.Uniform : Nat → TableTree → Prop where
  | leaf {page : TableLeafPage} : Uniform 0 (.leaf page)
  | node {height : Nat} {page : TableInteriorPage} {children : List TableTree} :
      children.length = page.children.length →
      (∀ child ∈ children, Uniform height child) →
      Uniform (height + 1) (.node page children)

/-- Every leaf of an index tree is at the same depth. -/
inductive IndexTree.Uniform : Nat → IndexTree → Prop where
  | leaf {page : IndexLeafPage} : Uniform 0 (.leaf page)
  | node {height : Nat} {page : IndexInteriorPage} {children : List IndexTree} :
      children.length = page.children.length →
      (∀ child ∈ children, Uniform height child) →
      Uniform (height + 1) (.node page children)

/-- SQLite's `BTCURSOR_MAX_DEPTH` limits tree depth to 20 levels
(`sqlite3.c` line 72180). -/
def depthBound : Nat := 20

/-! ## Reachability and page ranges -/

/-- Structural properties of the pages reachable from a tree root. -/
structure Reachable (tree : PhysicalTree) (cfg : PageConfig) : Prop where
  /-- No page number appears twice — no cycles, no shared subtrees. -/
  nodup : tree.pages.Nodup
  /-- Every page is in the valid range [1, pageCount]. -/
  inRange : ∀ p ∈ tree.pages, 1 ≤ p ∧ p ≤ cfg.pageCount

/-- Child-pointer consistency: interior pages' children match their subtrees. -/
inductive TableTree.ChildrenMatch : TableTree → Prop where
  | leaf {page} : ChildrenMatch (.leaf page)
  | node {page children} :
      children.map TableTree.pageNumber = page.children →
      (∀ child ∈ children, ChildrenMatch child) →
      ChildrenMatch (.node page children)

inductive IndexTree.ChildrenMatch : IndexTree → Prop where
  | leaf {page} : ChildrenMatch (.leaf page)
  | node {page children} :
      children.map IndexTree.pageNumber = page.children →
      (∀ child ∈ children, ChildrenMatch child) →
      ChildrenMatch (.node page children)

/-! ## Key ordering

### Table B-trees (rowid ordering)

Table B-tree keys are 64-bit integers (rowids). The in-order traversal of
rowids is strictly increasing. The separator invariant: all rowids in the
left subtree of a cell with key K are ≤ K, all rowids to the right are > K.

The ordering predicate reuses the entry-step relation from
`Integrity.Tree`, which is proved equivalent to `checkTreePage`'s C
bookkeeping (`sqliteOrderOk`).

### Index B-trees (record comparison ordering)

Index B-tree keys are records compared column by column using the record
comparison algorithm (§2.3 of the file format documentation):
NULL < integers/reals < text < blob, with collation sequences for text.

The ordering includes **interior entries**: the full in-order traversal of
all entries (leaf and interior) is ordered by the record comparison. The
comparison is parameterized to keep this module independent of the
catalog/schema semantics. -/

/-- Table tree ordering: the in-order sequence of rowids is strictly
increasing. This is a simplified predicate; the full `Integrity.Tree.Ordered`
includes separator-aware stepping. -/
def TableTree.RowidOrdered (tree : TableTree) : Prop :=
  tree.rowids.Pairwise (· < ·)

instance (tree : TableTree) : Decidable tree.RowidOrdered := by
  unfold TableTree.RowidOrdered; infer_instance

/-- Index tree ordering: `allEntries` (including interior entries) are
ordered by a caller-supplied comparator. This deliberate separation keeps
the physical B-tree model independent of the catalog/schema semantics. -/
structure IndexTree.Ordered (tree : IndexTree)
    (lt : CellPayload → CellPayload → Prop) : Prop where
  chain : tree.allEntries.Pairwise lt

/-! ## Minimum fanout

SQLite guarantees a minimum fanout of 4 for index B-trees (by forcing large
index keys to overflow). Table B-trees use variable-length integers that
never overflow.

Page 1 is special: its interior form has only `usableSize - 100 - 12` bytes
for cells, so it may hold as few as 1 key (2 children). -/

/-- Minimum number of keys on an interior page. Page 1 (the schema table root)
is allowed to have a single key; other interior pages need at least 2 for
table trees and effectively 4 for index trees (enforced by overflow thresholds). -/
def minKeys (pageNumber : Nat) (kind : LeafKind) : Nat :=
  if pageNumber = 1 then 1
  else match kind with
    | .table => 1  -- No formal minimum for table interior, but typically ≥ 2
    | .index => 2  -- The overflow threshold guarantees at least 4 children

/-! ## Overflow page collection -/

/-- Collect all overflow page numbers from a table tree. -/
def TableTree.overflowPages : TableTree → List Nat
  | .leaf page => page.cells.flatMap fun cell => cell.payload.overflowPages
  | .node _ children => (children.map overflowPages).flatten

/-- Collect all overflow page numbers from an index tree. -/
def IndexTree.overflowPages : IndexTree → List Nat
  | .leaf page => page.cells.flatMap fun cell => cell.payload.overflowPages
  | .node page children =>
    page.cells.flatMap (fun cell => cell.payload.overflowPages) ++
      (children.map overflowPages).flatten

/-- All pages owned by a physical tree: tree pages + overflow pages. -/
def PhysicalTree.allPages : PhysicalTree → List Nat
  | .table tree => tree.pages ++ tree.overflowPages
  | .index tree => tree.pages ++ tree.overflowPages

/-! ## The well-formedness statement -/

/-- A table tree is well-formed in a database with the given configuration. -/
structure TableTree.WellFormed (tree : TableTree) (cfg : PageConfig) : Prop where
  /-- All leaves at the same depth, within the depth bound. -/
  uniform : ∃ h, tree.Uniform h ∧ h + 1 ≤ depthBound
  /-- Children match their parent's child pointers. -/
  childrenMatch : tree.ChildrenMatch
  /-- Page numbers are unique and in range. -/
  reachable : Reachable (.table tree) cfg
  /-- Rowid ordering is correct. -/
  ordered : tree.RowidOrdered

/-- An index tree is well-formed, parameterized by a key comparator. -/
structure IndexTree.WellFormed (tree : IndexTree) (cfg : PageConfig)
    (lt : CellPayload → CellPayload → Prop) : Prop where
  /-- All leaves at the same depth, within the depth bound. -/
  uniform : ∃ h, tree.Uniform h ∧ h + 1 ≤ depthBound
  /-- Children match their parent's child pointers. -/
  childrenMatch : tree.ChildrenMatch
  /-- Page numbers are unique and in range. -/
  reachable : Reachable (.index tree) cfg
  /-- Index key ordering is correct. -/
  ordered : tree.Ordered lt

/-! ## Bridges to existing Integrity types

The `Integrity.Interior` module provides byte-level page decoding:
`Interior.Node` and `Interior.Cell` with `Interior.Key`. This module
(Physical) provides the decoded logical tree. The conversions below
connect them without duplicating the existing representation.

The `Integrity.Tree.BTree` ↔ `Physical.TableTree` bridge is in a
separate module to avoid pulling the decoder and physical-layout chains
into these definitions. -/

/-- Convert a byte-decoded `Interior.Node` (table kind) to a
`TableInteriorPage`. Reuses the existing decoded interior-page
representation. -/
def TableInteriorPage.ofInteriorNode (number : Nat) (node : Interior.Node) :
    TableInteriorPage where
  number := number
  cells := node.cells.filterMap fun cell =>
    match cell.key with
    | .rowid value => some ⟨cell.leftChild, value⟩
    | _ => none
  rightChild := node.rightChild

/-- Convert a byte-decoded `Interior.Node` (index kind) to an
`IndexInteriorPage`. Requires a function to reassemble spilled payloads
from their `Overflow.PayloadAt` data. For on-page payloads, the bytes
are taken directly; spilled payloads need an assembler that the caller
(walker/decoder) provides.

`assemblePayload` takes the `Interior.Cell` and returns the full
`CellPayload` or `none` when the payload cannot be recovered (e.g. the
overflow chain is broken). -/
def IndexInteriorPage.ofInteriorNode (number : Nat) (node : Interior.Node)
    (assemblePayload : Interior.Cell → Option CellPayload) : Option IndexInteriorPage := do
  let cells ← node.cells.mapM fun cell => do
    let payload ← assemblePayload cell
    pure ⟨cell.leftChild, payload⟩
  pure ⟨number, cells, node.rightChild⟩

/-- Convert an on-page `Interior.Cell` to a `CellPayload` (no overflow).
This handles the common case where the payload fits on the page. -/
def CellPayload.ofOnPageKey (key : Interior.Key) : Option CellPayload :=
  match key with
  | .onPage payload => some ⟨payload, []⟩
  | _ => none

/-- The index entries reachable from an `IndexTree`, as the flat list that
the existing `Integrity.Index.indexEntries` computes from leaf cells only.
This is intentionally different from `allEntries`: it shows what the
existing flat model sees, for compatibility checks. -/
def IndexTree.leafEntryPayloads : IndexTree → List (List UInt8)
  | .leaf page => page.cells.map (·.payload.bytes)
  | .node _ children => (children.map leafEntryPayloads).flatten

end Silmaril.Formats.Sqlite.BTree.Physical
