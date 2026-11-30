module
public import Silmaril.Formats.Sqlite.Integrity.Model.Defs

/-! # Geometry, leaf-page layout and page ownership

Declarative statements of the physical checks, each beside the algorithm that
decides it. `Physical/Thms.lean` proves each algorithm equivalent to its
statement. The page checks mirror the parts of SQLite 3.54.1's
`checkTreePage` (`sqlite3.c` lines 83631–83920) that apply to leaf pages
without freeblocks or overflow; the ownership statement mirrors the
"never used" and "2nd reference" checks of `sqlite3BtreeIntegrityCheck`
(lines 83931–84070) for a database without freelist or pointer-map pages. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity

/-! ## Geometry -/

/-- SQLite's legal page sizes: the powers of two from 512 to 65536. -/
def LegalPageSize (size : Nat) : Prop := ∃ k, 9 ≤ k ∧ k ≤ 16 ∧ size = 2 ^ k

/-- The two-byte header fields denoting a legal page size. -/
def legalPageSizeField (field : Nat) : Bool :=
  field == 1 || [512, 1024, 2048, 4096, 8192, 16384, 32768].contains field

/-- The mandatory geometry: a legal page size, at least 480 usable bytes per
page, a page count SQLite can address, and every page inside the file. -/
structure Header.GeometryValid (header : Header) (fileLength : Nat) : Prop where
  field : header.pageSizeField < 65536
  pageSize : LegalPageSize header.pageSize
  usable : 480 ≤ header.usableSize
  nonempty : 0 < header.pageCount
  limit : header.pageCount ≤ 4294967294
  inFile : header.logicalLength ≤ fileLength

def Header.geometryOk (header : Header) (fileLength : Nat) : Bool :=
  legalPageSizeField header.pageSizeField && decide (480 ≤ header.usableSize) &&
    decide (0 < header.pageCount) && decide (header.pageCount ≤ 4294967294) &&
    decide (header.logicalLength ≤ fileLength)

/-- The trailing-data knob, a tightening above `GeometryValid.inFile`. -/
def Trailing.Allows : Trailing → Header → Nat → Prop
  | .exact, header, fileLength => fileLength = header.logicalLength
  | .wholePages, header, fileLength => (fileLength - header.logicalLength) % header.pageSize = 0
  | .anyBytes, _, _ => True

instance (trailing : Trailing) (header : Header) (fileLength : Nat) :
    Decidable (trailing.Allows header fileLength) := by
  cases trailing <;> unfold Trailing.Allows <;> infer_instance

def ByteRule.Allows : ByteRule → List UInt8 → Prop
  | .any, _ => True
  | .zero, bytes => ∀ byte ∈ bytes, byte = 0

instance (rule : ByteRule) (bytes : List UInt8) : Decidable (rule.Allows bytes) := by
  cases rule <;> unfold ByteRule.Allows <;> infer_instance

/-! ## Leaf pages -/

/-- Page one's b-tree header follows the 100-byte database header. -/
def headerOffset (number : Nat) : Nat := if number = 1 then 100 else 0

namespace Leaf
def contentStart (leaf : Leaf) : Nat := contentStartOfField leaf.contentStartField
/-- The end of the cell-pointer array: an eight-byte leaf header and two bytes
per cell. -/
def pointerEnd (number : Nat) (leaf : Leaf) : Nat := headerOffset number + 8 + 2 * leaf.cells.length
def rowids (leaf : Leaf) : List Int := (leaf.cells.filterMap Cell.rowid).map Int64.toInt
end Leaf

def Cell.stop (cell : Cell) : Nat := cell.offset + cell.size

/-- Two cells share no byte. -/
def Cell.Disjoint (a b : Cell) : Prop := a.stop ≤ b.offset ∨ b.stop ≤ a.offset

/-- The declarative layout of leaf page `number` with `usable` usable bytes.
Cells lie in the content area, use at least four bytes, and pairwise share no
byte; with no freeblocks, the fragment count is every content-area byte in no
cell; every record header lists at least one column (SQLite's "Bad cell
header size", line 83764, which allows an empty payload; here an empty
payload has no record and is rejected); table-leaf rowids strictly increase
in cell-pointer order. Records count by framing (`Cell.fields`), not by
whether their values decode. The
pointer array must end before the content area: stricter than SQLite, which
only requires `fragmented + contentStart` to reach past it
(`btreeComputeFreeSpace`, line 74923). -/
structure Leaf.Layout (usable number : Nat) (leaf : Leaf) : Prop where
  pointers : leaf.pointerEnd number ≤ leaf.contentStart
  content : leaf.contentStart ≤ usable
  minimal : ∀ cell ∈ leaf.cells, 4 ≤ cell.size
  inside : ∀ cell ∈ leaf.cells, leaf.contentStart ≤ cell.offset ∧ cell.stop ≤ usable
  disjoint : leaf.cells.Pairwise Cell.Disjoint
  fragments : leaf.contentStart + (leaf.cells.map Cell.size).sum + leaf.fragmented = usable
  keyed : ∀ cell ∈ leaf.cells, cell.rowid.isSome = (leaf.kind == .table)
  records : ∀ cell ∈ leaf.cells, cell.fields ≠ []
  rowids : leaf.rowids.Pairwise (· < ·)

/-- A leaf page that is laid out and satisfies the byte-region knobs. -/
structure Leaf.Valid (policy : Policy) (header : Header) (number : Nat) (leaf : Leaf) : Prop where
  layout : leaf.Layout header.usableSize number
  reservedTail : policy.reservedTail.Allows leaf.reservedTail
  unallocated : policy.unallocated.Allows leaf.unallocated

/-- In scope, every page is a valid leaf. -/
def PageValid (policy : Policy) (header : Header) (number : Nat) : Page → Prop
  | .leaf leaf => leaf.Valid policy header number
  | _ => False

/-- Insert into a list sorted by `le`, before the first element not below it. -/
def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: rest => if le a b then a :: b :: rest else b :: insertBy le a rest

/-- Insertion sort. The checks sort with it rather than `List.mergeSort`,
whose well-founded recursion the kernel does not evaluate; `Physical/Thms`
identifies it with Mathlib's `List.insertionSort`. -/
def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: rest => insertBy le a (sortBy le rest)

/-- Whether each adjacent pair of a list satisfies `r`. -/
def adjacentOk {α : Type} (r : α → α → Bool) : List α → Bool
  | a :: b :: rest => r a b && adjacentOk r (b :: rest)
  | _ => true

/-- Cells ordered by starting offset. -/
def Cell.OffsetLE (a b : Cell) : Prop := a.offset ≤ b.offset

instance : DecidableRel Cell.OffsetLE := fun a b => inferInstanceAs (Decidable (a.offset ≤ b.offset))

/-- Disjointness by sorting cells by offset and comparing neighbours, as
SQLite's coverage check does with a min-heap. -/
def cellsDisjointOk (cells : List Cell) : Bool :=
  adjacentOk (fun a b => decide (a.stop ≤ b.offset))
    (sortBy (fun a b => decide (Cell.OffsetLE a b)) cells)

def Leaf.layoutOk (usable number : Nat) (leaf : Leaf) : Bool :=
  decide (leaf.pointerEnd number ≤ leaf.contentStart) && decide (leaf.contentStart ≤ usable) &&
    leaf.cells.all (fun cell => decide (4 ≤ cell.size)) &&
    leaf.cells.all (fun cell => decide (leaf.contentStart ≤ cell.offset ∧ cell.stop ≤ usable)) &&
    cellsDisjointOk leaf.cells &&
    decide (leaf.contentStart + (leaf.cells.map Cell.size).sum + leaf.fragmented = usable) &&
    leaf.cells.all (fun cell => cell.rowid.isSome == (leaf.kind == .table)) &&
    leaf.cells.all (fun cell => !cell.fields.isEmpty) &&
    adjacentOk (fun a b => decide (a < b)) leaf.rowids

def pageOk (policy : Policy) (header : Header) (number : Nat) : Page → Bool
  | .leaf leaf => leaf.layoutOk header.usableSize number &&
      decide (policy.reservedTail.Allows leaf.reservedTail) &&
      decide (policy.unallocated.Allows leaf.unallocated)
  | _ => false

/-! ## Ownership -/

/-- Global page ownership in scope: page one (the schema root) and the root
pages of the schema objects are exactly the pages `1..pageCount`, each once. -/
def Ownership (pageCount : Nat) (roots : List Nat) : Prop :=
  (1 :: roots).Perm (List.range' 1 pageCount)

/-- Ownership by sorting the claimed pages and comparing with `1..pageCount`. -/
def ownershipOk (pageCount : Nat) (roots : List Nat) : Bool :=
  sortBy (fun a b => decide (a ≤ b)) (1 :: roots) == List.range' 1 pageCount

end Silmaril.Formats.Sqlite.Integrity
