module

public import Silmaril.Formats.Sqlite.File.Reader.Defs
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public import Silmaril.Formats.Sqlite.Integrity.Interior.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs

/-!
# SQLite b-tree wire page views

This module is the shared b-tree **wire** layer above
`Silmaril.Formats.Sqlite.File.Reader`: it adds per-type cell spans and payload
framing to the canonical `File.Reader.BtreePageKind`, `BtreePageHeader`,
`btreeHeaderOffset`, and `readBtreeHeader` seam.

It deliberately reuses the landed byte primitives and logical decoders:

* `File.Image` / `File.View` remain the page codec and database-image API.
* `File.Reader` owns page-kind classification and common b-tree headers.
* leaf pages project to `Integrity.Leaf` through `decodeLeaf?`.
* interior pages project to `Integrity.Interior.Node` through `Interior.read?`.
* payload split math uses `Integrity.Overflow`'s `PayloadKind`, `localSize`,
  and `readPayload?` boundary.

The data carried here is a page-local read view: cell-pointer array, every
cell's byte spans, local payload view, optional first-overflow pointer span, the
reserved tail, and a pure forgetful projection to the existing logical page AST.
It covers all four standard SQLite b-tree page kinds (table/index ×
interior/leaf).  WITHOUT ROWID tables are index b-trees at this layer; catalog
interpretation remains outside this module.

A `none` result is not a corruption verdict.  This decoder is structural page
framing only and intentionally does not decide global ownership, tree order,
resource policy, operation support, WAL/recovery context, schema meaning, or
record values. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire

open Silmaril.Formats Silmaril.Formats.Sqlite

/-- The logical table/index tree family.  WITHOUT ROWID primary trees are `.index`. -/
def btreeKindTreeKind : File.Reader.BtreePageKind → Integrity.LeafKind
  | .tableInterior | .tableLeaf => .table
  | .indexInterior | .indexLeaf => .index

/-- Whether this page stores child pointers and a rightmost child pointer. -/
def btreeKindIsInterior : File.Reader.BtreePageKind → Bool
  | .tableInterior | .indexInterior => true
  | .tableLeaf | .indexLeaf => false

/-- Whether this page's cells carry b-tree payload bytes. -/
def btreeKindPayloadKind? : File.Reader.BtreePageKind → Option Integrity.Overflow.PayloadKind
  | .tableLeaf => some .tableLeaf
  | .indexLeaf | .indexInterior => some .index
  | .tableInterior => none

/-- A half-open byte interval `[start, stop)` relative to the start of a page. -/
structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

namespace Span

/-- A span lies inside the usable prefix of length `limit`. -/
def boundedOk (limit : Nat) (span : Span) : Bool :=
  decide (span.start ≤ span.stop) && decide (span.stop ≤ limit)

/-- Number of bytes in a half-open span. -/
def length (span : Span) : Nat := span.stop - span.start

end Span

/-- The decoded start of the cell-content area (`0` denotes `65536`). -/
def contentStart (header : File.Reader.BtreePageHeader) : Nat :=
  Integrity.contentStartOfField header.contentStart

/-- Start of the two-byte cell-pointer array. -/
def pointerArrayStart (header : File.Reader.BtreePageHeader) : Nat :=
  header.offset + header.kind.headerSize

/-- Span occupied by the cell-pointer array. -/
def pointerArraySpan (header : File.Reader.BtreePageHeader) : Span :=
  let start := pointerArrayStart header
  ⟨start, start + 2 * header.cellCount⟩

/-- Header/layout coherence independent of the cell bodies.  This stays a wire
layout predicate, not an operation-support policy. -/
def headerCoherentOk (usableSize : Nat) (header : File.Reader.BtreePageHeader) : Bool :=
  (pointerArraySpan header).boundedOk usableSize &&
    decide ((header.rightMost.isSome) = btreeKindIsInterior header.kind) &&
    decide ((pointerArraySpan header).stop ≤ contentStart header) &&
    decide (contentStart header ≤ usableSize)

/-- The local part of a table or index payload, plus the optional first overflow pointer. -/
structure PayloadView where
  kind : Integrity.Overflow.PayloadKind
  length : Nat
  payloadStart : Nat
  localLength : Nat
  localSpan : Span
  localView : File.View
  overflowPointerSpan? : Option Span
  firstOverflow? : Option Nat

namespace PayloadView

/-- Stop just past the payload bytes and optional overflow pointer stored on this page. -/
def stop (payload : PayloadView) : Nat :=
  match payload.overflowPointerSpan? with
  | some span => span.stop
  | none => payload.localSpan.stop

/-- Structural checks for spans that the executable decoder also enforces. -/
def coherentOk (usableSize : Nat) (payload : PayloadView) : Bool :=
  payload.localSpan.boundedOk usableSize &&
    decide (payload.localSpan.start = payload.payloadStart) &&
    decide (payload.localSpan.length = payload.localLength) &&
    decide (payload.localView.length = payload.localLength) &&
    match payload.overflowPointerSpan?, payload.firstOverflow? with
    | none, none => decide (payload.localLength = payload.length)
    | some span, some _ =>
        span.boundedOk usableSize && decide (span.start = payload.localSpan.stop) &&
          decide (span.stop = payload.localSpan.stop + 4) &&
          decide (payload.localLength = Integrity.Overflow.localSize payload.kind usableSize payload.length) &&
          decide (payload.localLength < payload.length)
    | _, _ => false

/-- Reconstruct the full payload through the existing overflow-chain API.  This
is optional and remains separate from page-local framing. -/
def readOverflow? (file : File.View) (g : Integrity.Overflow.Geometry) (page : File.View)
    (payload : PayloadView) : Option Integrity.Overflow.Payload :=
  Integrity.Overflow.readPayload? file g page payload.kind payload.payloadStart payload.length

end PayloadView

/-- A page-local cell frame.  Table interior cells have `payload? = none` and
carry `leftChild?` plus `rowid?`.  Index interiors carry `leftChild?` plus a
payload.  Leaves have no child pointer; table leaves additionally carry rowids. -/
structure CellView where
  kind : File.Reader.BtreePageKind
  offset : Nat
  leftChild? : Option Nat
  rowid? : Option Int64
  headerSpan : Span
  payload? : Option PayloadView
  span : Span

namespace CellView

/-- The payload kind this cell should have, if any. -/
def expectedPayloadKind? (cell : CellView) : Option Integrity.Overflow.PayloadKind :=
  btreeKindPayloadKind? cell.kind

/-- Structural coherence of the cell spans and page-kind-specific fields. -/
def coherentOk (usableSize : Nat) (cell : CellView) : Bool :=
  cell.headerSpan.boundedOk usableSize && cell.span.boundedOk usableSize &&
    decide (cell.span.start = cell.offset) &&
    decide (cell.headerSpan.start = cell.offset) &&
    decide (cell.headerSpan.stop ≤ cell.span.stop) &&
    decide (4 ≤ cell.span.length) &&
    match cell.kind, cell.leftChild?, cell.rowid?, cell.payload? with
    | .tableInterior, some _, some _, none => true
    | .indexInterior, some _, none, some payload =>
        payload.coherentOk usableSize && decide (payload.kind = .index) &&
          decide (cell.headerSpan.stop = payload.payloadStart) &&
          decide (cell.span.stop = max (cell.offset + 4) payload.stop)
    | .tableLeaf, none, some _, some payload =>
        payload.coherentOk usableSize && decide (payload.kind = .tableLeaf) &&
          decide (cell.headerSpan.stop = payload.payloadStart) &&
          decide (cell.span.stop = max (cell.offset + 4) payload.stop)
    | .indexLeaf, none, none, some payload =>
        payload.coherentOk usableSize && decide (payload.kind = .index) &&
          decide (cell.headerSpan.stop = payload.payloadStart) &&
          decide (cell.span.stop = max (cell.offset + 4) payload.stop)
    | _, _, _, _ => false

end CellView

/-- The existing logical page types to which the wire view forgets its spans. -/
inductive LogicalPage where
  | leaf (leaf : Integrity.Leaf)
  | interior (node : Integrity.Interior.Node)

namespace LogicalPage

def kind : LogicalPage → File.Reader.BtreePageKind
  | .leaf contents => match contents.kind with | .table => .tableLeaf | .index => .indexLeaf
  | .interior node => match node.kind with | .table => .tableInterior | .index => .indexInterior

end LogicalPage

/-- A page-local b-tree read view with a forgetful projection to the existing
logical decoder result. -/
structure PageView where
  number : Nat
  usableSize : Nat
  page : File.View
  header : File.Reader.BtreePageHeader
  pointerArraySpan : Span
  pointers : List Nat
  cells : List CellView
  reservedTail : File.View
  logical : LogicalPage

namespace PageView

/-- Forget physical spans and local byte views, reusing the existing logical AST. -/
def forget (view : PageView) : LogicalPage := view.logical

/-- The physical page kind. -/
def kind (view : PageView) : File.Reader.BtreePageKind := view.header.kind

/-- Executable coherence predicate for successful structural framing. -/
def coherentOk (view : PageView) : Bool :=
  headerCoherentOk view.usableSize view.header &&
    view.pointerArraySpan.boundedOk view.usableSize &&
    decide (view.header.page = view.number) &&
    decide (view.header.offset = File.Reader.btreeHeaderOffset view.number) &&
    decide (view.pointerArraySpan = Wire.pointerArraySpan view.header) &&
    decide (view.pointers.length = view.header.cellCount) &&
    decide (view.cells.length = view.header.cellCount) &&
    view.cells.all (fun cell => cell.kind = view.kind && cell.coherentOk view.usableSize) &&
    decide (view.reservedTail.length = view.page.length - view.usableSize) &&
    decide (view.logical.kind = view.kind)

/-- Relational form of the forgetful projection. -/
def Forgets (view : PageView) (logical : LogicalPage) : Prop := view.forget = logical

end PageView

/-- Read a payload frame beginning at `payloadStart` inside the usable page prefix. -/
def readPayloadView? (usable : File.View) (usableSize : Nat) (kind : Integrity.Overflow.PayloadKind)
    (length payloadStart : Nat) : Option PayloadView :=
  if length ≤ Integrity.Overflow.PayloadKind.maxLocal kind usableSize then do
    let localView ← usable.sub? payloadStart length
    pure {
      kind, length, payloadStart, localLength := length,
      localSpan := ⟨payloadStart, payloadStart + length⟩,
      localView, overflowPointerSpan? := none, firstOverflow? := none }
  else do
    let localLength := Integrity.Overflow.localSize kind usableSize length
    let localView ← usable.sub? payloadStart localLength
    let first ← usable.be? (payloadStart + localLength) 4
    pure {
      kind, length, payloadStart, localLength,
      localSpan := ⟨payloadStart, payloadStart + localLength⟩,
      localView, overflowPointerSpan? := some ⟨payloadStart + localLength, payloadStart + localLength + 4⟩,
      firstOverflow? := some first }

/-- Read a cell frame at an offset from the usable page prefix. -/
def readCellView? (usable : File.View) (usableSize : Nat) (kind : File.Reader.BtreePageKind)
    (offset : Nat) : Option CellView :=
  match kind with
  | .tableInterior => do
      let left ← usable.be? offset 4
      let (raw, keyEnd) ← Varint.readNat? usable (offset + 4)
      let rowid := Int64.ofInt (File.signed 8 raw)
      pure {
        kind, offset, leftChild? := some left, rowid? := some rowid,
        headerSpan := ⟨offset, keyEnd⟩, payload? := none,
        span := ⟨offset, max (offset + 4) keyEnd⟩ }
  | .indexInterior => do
      let left ← usable.be? offset 4
      let start := offset + 4
      let (length, payloadStart) ← Varint.readNat? usable start
      if ¬ (payloadStart ≤ start + 8 ∧ length < 2 ^ 32) then none else do
        let payload ← readPayloadView? usable usableSize .index length payloadStart
        pure {
          kind, offset, leftChild? := some left, rowid? := none,
          headerSpan := ⟨offset, payloadStart⟩, payload? := some payload,
          span := ⟨offset, max (offset + 4) payload.stop⟩ }
  | .tableLeaf => do
      let (length, rowid?, payloadStart) ← Integrity.cellHeader? usable .table offset
      let some rowid := rowid? | none
      let payload ← readPayloadView? usable usableSize .tableLeaf length payloadStart
      pure {
        kind, offset, leftChild? := none, rowid? := some rowid,
        headerSpan := ⟨offset, payloadStart⟩, payload? := some payload,
        span := ⟨offset, max (offset + 4) payload.stop⟩ }
  | .indexLeaf => do
      let (length, rowid?, payloadStart) ← Integrity.cellHeader? usable .index offset
      if rowid?.isSome then none else do
        let payload ← readPayloadView? usable usableSize .index length payloadStart
        pure {
          kind, offset, leftChild? := none, rowid? := none,
          headerSpan := ⟨offset, payloadStart⟩, payload? := some payload,
          span := ⟨offset, max (offset + 4) payload.stop⟩ }

/-- Read a page, but do not yet require this module's executable coherence predicate. -/
def readPageUnchecked? (image : File.Image) (number : Nat) : Option PageView := do
  let header ← match File.Reader.readBtreeHeader image number with
    | .ok header => some header
    | .error _ => none
  let page ← image.page? number
  let usable ← image.usablePage? number
  let pointerArraySpan := Wire.pointerArraySpan header
  let pointers ← (List.range header.cellCount).mapM fun i =>
    usable.be? (pointerArrayStart header + 2 * i) 2
  let cells ← pointers.mapM (readCellView? usable image.header.usableSize header.kind)
  let reservedTail ← page.sub? image.header.usableSize (page.length - image.header.usableSize)
  let logical ← match header.kind with
    | .tableLeaf => LogicalPage.leaf <$> Integrity.decodeLeaf? page image.header.usableSize number .table
    | .indexLeaf => LogicalPage.leaf <$> Integrity.decodeLeaf? page image.header.usableSize number .index
    | .tableInterior => LogicalPage.interior <$> Integrity.Interior.read? page image.header.usableSize number
    | .indexInterior => LogicalPage.interior <$> Integrity.Interior.read? page image.header.usableSize number
  pure {
    number, usableSize := image.header.usableSize, page, header, pointerArraySpan,
    pointers, cells, reservedTail, logical }

/-- Read and validate a coherent page-local b-tree wire view. -/
def readPage? (image : File.Image) (number : Nat) : Option PageView :=
  match readPageUnchecked? image number with
  | some view => if _h : view.coherentOk = true then some view else none
  | none => none

/-- Alias for callers that prefer the older image-page wording. -/
def readImagePage? (image : File.Image) (number : Nat) : Option PageView :=
  readPage? image number

/-- Parse a database image and read one b-tree page. -/
def readDatabasePage? (source : Bytes) (number : Nat) : Option PageView := do
  let image ← File.parse? source
  readPage? image number

end Silmaril.Formats.Sqlite.BTree.Wire
