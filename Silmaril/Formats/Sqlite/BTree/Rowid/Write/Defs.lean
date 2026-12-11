module

public import Silmaril.Formats.Sqlite.File.Write.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Compact writer for ordinary SQLite rowid-table b-trees

A reusable executable writer for the VACUUM path. It writes rowid cells into one
table leaf, or into leaf pages under a single table-interior root. Payloads are
split with the shared SQLite overflow rules from `Integrity.Overflow`; overflow
pages are allocated by a finite consecutive-page allocator and encoded with
big-endian next-page links. Multi-level interior output remains an explicit
writer gap.
-/
@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Rowid.Write

open Silmaril.Formats

structure Cell where
  key : Int64
  payload : Bytes
  deriving DecidableEq

structure Page where
  number : Nat
  bytes : List UInt8
  deriving DecidableEq, Repr

structure Plan where
  root : Nat
  next : Nat
  pages : List Page
  deriving DecidableEq, Repr

inductive Error where
  | overflowPayload
  | pageFull (page : Nat)
  | emptyInterior
  | tooManyLeaves
  deriving DecidableEq, Repr

def be := File.Write.be

def payloadLocalLength (pageSize : Nat) (cell : Cell) : Nat :=
  Integrity.Overflow.localSize .tableLeaf pageSize cell.payload.length

def frameLength (pageSize : Nat) (cell : Cell) : Nat :=
  let localLength := payloadLocalLength pageSize cell
  max 4 ((Varint.encode (UInt64.ofNat cell.payload.length)).length +
    (Varint.encode cell.key.toUInt64).length + localLength +
    if localLength == cell.payload.length then 0 else 4)

/-- SQLite rowid-table leaf cells keep the payload length varint, rowid varint,
the local payload prefix, and an overflow pointer exactly when the shared split
rules spill. The cell is padded to at least four bytes so free-space accounting
agrees with SQLite's minimum cell-size convention. -/
def Cell.bytes (pageSize : Nat) (firstOverflow? : Option Nat) (cell : Cell) : List UInt8 :=
  let localLength := payloadLocalLength pageSize cell
  let data := (Varint.encode (UInt64.ofNat cell.payload.length)).toList ++
    (Varint.encode cell.key.toUInt64).toList ++ cell.payload.toList.take localLength ++
    match firstOverflow? with
    | some first => be 4 first
    | none => []
  data ++ List.replicate (4 - data.length) 0

def contentField (pageSize start : Nat) : Nat :=
  if pageSize = 65536 ∧ start = 65536 then 0 else start

def offsets : Nat → List (List UInt8) → List Nat
  | _, [] => []
  | start, cell :: cells => start :: offsets (start + cell.length) cells

def layoutLeafBytes (pageSize number : Nat) (leading : List UInt8)
    (cellBytes : List (List UInt8)) : Except Error Page := do
  let contents := cellBytes.flatten
  let start := pageSize - contents.length
  let used := leading.length + 8 + 2 * cellBytes.length
  if used + contents.length ≤ pageSize then
    pure ⟨number, leading ++ [13, 0, 0] ++ be 2 cellBytes.length ++ be 2 (contentField pageSize start) ++ [0] ++
      (offsets start cellBytes).flatMap (be 2) ++ List.replicate (start - used) 0 ++ contents⟩
  else
    throw (.pageFull number)

def fitsLeaf (pageSize leadingLength : Nat) (cells : List Cell) : Bool :=
  let content := (cells.map (frameLength pageSize)).sum
  leadingLength + 8 + 2 * cells.length + content ≤ pageSize

partial def takeLeaf (pageSize leadingLength : Nat) : List Cell → List Cell → List Cell × List Cell
  | [], acc => (acc.reverse, [])
  | cell :: rest, acc =>
      let candidate := cell :: acc
      if fitsLeaf pageSize leadingLength candidate.reverse then
        takeLeaf pageSize leadingLength rest candidate
      else
        (acc.reverse, cell :: rest)

partial def packLeaves (pageSize leadingLength : Nat) : List Cell → Except Error (List (List Cell))
  | [] => pure [[]]
  | cells => do
      let (chunk, rest) := takeLeaf pageSize leadingLength cells []
      if chunk.isEmpty then throw .overflowPayload
      else if rest.isEmpty then pure [chunk]
      else
        let more ← packLeaves pageSize 0 rest
        pure (chunk :: more)

partial def overflowChunks (content : Nat) : List UInt8 → List (List UInt8)
  | [] => []
  | bytes =>
      if content == 0 then []
      else bytes.take content :: overflowChunks content (bytes.drop content)

def layoutOverflowChain (pageSize first : Nat) (bytes : List UInt8) : Except Error (List Page) := do
  let content := pageSize - 4
  if content == 0 then throw .overflowPayload
  let chunks := overflowChunks content bytes
  pure <| chunks.zipIdx.map fun (chunk, index) =>
    let number := first + index
    let next := if index + 1 < chunks.length then number + 1 else 0
    ⟨number, be 4 next ++ chunk ++ List.replicate (pageSize - 4 - chunk.length) 0⟩

partial def serializeCells (pageSize : Nat) : Nat → List Cell → Except Error (List (List UInt8) × List Page × Nat)
  | next, [] => pure ([], [], next)
  | next, cell :: rest => do
      let localLength := payloadLocalLength pageSize cell
      let (first?, overflow, next) ←
        if localLength == cell.payload.length then
          pure (none, [], next)
        else
          let tail := cell.payload.toList.drop localLength
          let overflow ← layoutOverflowChain pageSize next tail
          pure (some next, overflow, next + overflow.length)
      let bytes := cell.bytes pageSize first?
      let (more, moreOverflow, next) ← serializeCells pageSize next rest
      pure (bytes :: more, overflow ++ moreOverflow, next)

def layoutLeaf (pageSize number : Nat) (leading : List UInt8) (next : Nat)
    (cells : List Cell) : Except Error (Page × List Page × Nat) := do
  let (cellBytes, overflow, next) ← serializeCells pageSize next cells
  let page ← layoutLeafBytes pageSize number leading cellBytes
  pure (page, overflow, next)

/-- A table-interior cell: left-child pointer and the maximum rowid accepted by
that left child. -/
def interiorCellBytes (leftChild : Nat) (separator : Int64) : List UInt8 :=
  be 4 leftChild ++ (Varint.encode separator.toUInt64).toList

def layoutInterior (pageSize number : Nat) (leading : List UInt8)
    (children : List (Nat × Int64)) : Except Error Page := do
  match children.reverse with
  | [] => throw .emptyInterior
  | (rightChild, _) :: leftRev =>
      let left := leftRev.reverse
      let cellBytes := left.map fun entry => interiorCellBytes entry.1 entry.2
      let contents := cellBytes.flatten
      let start := pageSize - contents.length
      let used := leading.length + 12 + 2 * cellBytes.length
      if cellBytes.length > 0xffff then throw .tooManyLeaves
      else if used + contents.length ≤ pageSize then
        pure ⟨number, leading ++ [5, 0, 0] ++ be 2 cellBytes.length ++ be 2 (contentField pageSize start) ++ [0] ++
          be 4 rightChild ++ (offsets start cellBytes).flatMap (be 2) ++
          List.replicate (start - used) 0 ++ contents⟩
      else
        throw .tooManyLeaves

def lastKey? : List Cell → Option Int64
  | [] => none
  | [cell] => some cell.key
  | _ :: rest => lastKey? rest

partial def layoutLeaves (pageSize start next : Nat) : List (List Cell) → Except Error (List Page × List Page × Nat)
  | [] => pure ([], [], next)
  | chunk :: rest => do
      let number := start
      let (page, overflow, next) ← layoutLeaf pageSize number [] next chunk
      let (pages, moreOverflow, next) ← layoutLeaves pageSize (start + 1) next rest
      pure (page :: pages, overflow ++ moreOverflow, next)

/-- Encode a compact rowid table. `root` is the root page number. If more than
one leaf page is needed, leaf children are allocated consecutively starting at
`childStart`, and the root is a table-interior page. Overflow chains, when
needed, are allocated consecutively after the table's b-tree pages. -/
def encode (pageSize root childStart : Nat) (leading : List UInt8) (cells : List Cell) : Except Error Plan := do
  if fitsLeaf pageSize leading.length cells then
    let overflowStart := max (root + 1) childStart
    let (page, overflow, next) ← layoutLeaf pageSize root leading overflowStart cells
    pure ⟨root, next, page :: overflow⟩
  else
    let leafChunks ← packLeaves pageSize 0 cells
    let overflowStart := childStart + leafChunks.length
    let (leaves, overflow, next) ← layoutLeaves pageSize childStart overflowStart leafChunks
    let children ← leafChunks.zipIdx.mapM fun (chunk, index) => do
      let key ← match lastKey? chunk with
        | some key => pure key
        | none => throw .emptyInterior
      pure (childStart + index, key)
    let rootPage ← layoutInterior pageSize root leading children
    pure ⟨root, next, rootPage :: leaves ++ overflow⟩

end Silmaril.Formats.Sqlite.BTree.Rowid.Write
