module

public import Silmaril.Formats.Sqlite.File.Write.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Compact writer for ordinary SQLite rowid-table b-trees

A reusable executable writer for the VACUUM path. It writes local-payload rowid
cells into one table leaf, or into leaf pages under a single table-interior
root. It does not write overflow chains or multi-level interior trees; callers
must treat those as explicit unsupported writer gaps.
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

/-- SQLite rowid-table leaf cells keep the payload length varint, rowid varint
and payload, padded to at least four bytes so free-space accounting agrees with
SQLite's minimum cell-size convention. -/
def Cell.bytes (cell : Cell) : List UInt8 :=
  let data := (Varint.encode (UInt64.ofNat cell.payload.length)).toList ++
    (Varint.encode cell.key.toUInt64).toList ++ cell.payload.toList
  data ++ List.replicate (4 - data.length) 0

def contentField (pageSize start : Nat) : Nat :=
  if pageSize = 65536 ∧ start = 65536 then 0 else start

def offsets : Nat → List (List UInt8) → List Nat
  | _, [] => []
  | start, cell :: cells => start :: offsets (start + cell.length) cells

def layoutLeaf (pageSize number : Nat) (leading : List UInt8) (cells : List Cell) : Except Error Page := do
  let cellBytes := cells.map Cell.bytes
  let contents := cellBytes.flatten
  let start := pageSize - contents.length
  let used := leading.length + 8 + 2 * cells.length
  if used + contents.length ≤ pageSize then
    pure ⟨number, leading ++ [13, 0, 0] ++ be 2 cells.length ++ be 2 (contentField pageSize start) ++ [0] ++
      (offsets start cellBytes).flatMap (be 2) ++ List.replicate (start - used) 0 ++ contents⟩
  else
    throw (.pageFull number)

def fitsLeaf (pageSize leadingLength : Nat) (cells : List Cell) : Bool :=
  let content := (cells.map Cell.bytes).flatten.length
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

/-- Encode a compact rowid table. `root` is the root page number. If more than
one leaf page is needed, leaf children are allocated consecutively starting at
`childStart`, and the root is a table-interior page. -/
def encode (pageSize root childStart : Nat) (leading : List UInt8) (cells : List Cell) : Except Error Plan := do
  if cells.any (fun cell => cell.payload.length > pageSize - 35) then throw .overflowPayload
  if fitsLeaf pageSize leading.length cells then
    let page ← layoutLeaf pageSize root leading cells
    pure ⟨root, max (root + 1) childStart, [page]⟩
  else
    let leafChunks ← packLeaves pageSize 0 cells
    let leaves ← leafChunks.zipIdx.mapM fun (chunk, index) => layoutLeaf pageSize (childStart + index) [] chunk
    let children ← leafChunks.zipIdx.mapM fun (chunk, index) => do
      let key ← match lastKey? chunk with
        | some key => pure key
        | none => throw .emptyInterior
      pure (childStart + index, key)
    let rootPage ← layoutInterior pageSize root leading children
    pure ⟨root, childStart + leaves.length, rootPage :: leaves⟩

end Silmaril.Formats.Sqlite.BTree.Rowid.Write
