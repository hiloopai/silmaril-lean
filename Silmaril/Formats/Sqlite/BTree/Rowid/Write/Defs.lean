module

public import Silmaril.Formats.Sqlite.File.Write.Defs
public import Silmaril.Formats.Sqlite.Integrity.Overflow.Defs
public import Silmaril.Formats.Sqlite.Varint.Defs

/-! # Compact writer for ordinary SQLite rowid-table b-trees

A reusable executable writer for the VACUUM path. It writes rowid cells into a
balanced tree of packed leaves and separator pages. Payloads are
split with the shared SQLite overflow rules from `Integrity.Overflow`; overflow
pages are allocated by ordinal and encoded with
big-endian next-page links.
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

/-- Root and page numbers are physical. Next is the first unused allocation ordinal. -/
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

/-- Packed page framing shared by table and index writers. -/
def layoutPage (pageSize number : Nat) (leading : List UInt8)
    (kind : UInt8) (right? : Option Nat)
    (cellBytes : List (List UInt8)) : Except Error Page := do
  let contents := cellBytes.flatten
  let start := pageSize - contents.length
  let right := right?.toList.flatMap (be 4)
  let used := leading.length + 8 + right.length + 2 * cellBytes.length
  if used + contents.length ≤ pageSize then
    pure ⟨number, leading ++ [kind, 0, 0] ++ be 2 cellBytes.length ++ be 2 (contentField pageSize start) ++ [0] ++
      right ++ (offsets start cellBytes).flatMap (be 2) ++ List.replicate (start - used) 0 ++ contents⟩
  else
    throw (.pageFull number)

def fitsLeaf (pageSize leadingLength : Nat) (cells : List Cell) : Bool :=
  let content := (cells.map (frameLength pageSize)).sum
  leadingLength + 8 + 2 * cells.length + content ≤ pageSize

def packLeaves (pageSize : Nat) (cells : List Cell) : Except Error (List (List Cell)) := do
  let mut chunks := []
  let mut chunk : List Cell := []
  let mut used := 8
  for cell in cells do
    let size := 2 + frameLength pageSize cell
    if 8 + size > pageSize then throw .overflowPayload
    if used + size > pageSize then
      chunks := chunk.reverse :: chunks
      chunk := []
      used := 8
    chunk := cell :: chunk
    used := used + size
  pure (chunk.reverse :: chunks).reverse

partial def overflowChunks (content : Nat) : List UInt8 → List (List UInt8)
  | [] => []
  | bytes =>
      if content == 0 then []
      else bytes.take content :: overflowChunks content (bytes.drop content)

def layoutOverflowChain (pageSize first : Nat) (bytes : List UInt8)
    (address : Nat → Nat := id) : Except Error (List Page) := do
  let content := pageSize - 4
  if content == 0 then throw .overflowPayload
  let chunks := overflowChunks content bytes
  pure <| chunks.zipIdx.map fun (chunk, index) =>
    let number := address (first + index)
    let next := if index + 1 < chunks.length then address (first + index + 1) else 0
    ⟨number, be 4 next ++ chunk ++ List.replicate (pageSize - 4 - chunk.length) 0⟩

partial def serializeCells (pageSize : Nat) (address : Nat → Nat) : Nat → List Cell → Except Error (List (List UInt8) × List Page × Nat)
  | next, [] => pure ([], [], next)
  | next, cell :: rest => do
      let localLength := payloadLocalLength pageSize cell
      let (first?, overflow, next) ←
        if localLength == cell.payload.length then
          pure (none, [], next)
        else
          let tail := cell.payload.toList.drop localLength
          let overflow ← layoutOverflowChain pageSize next tail address
          pure (some (address next), overflow, next + overflow.length)
      let bytes := cell.bytes pageSize first?
      let (more, moreOverflow, next) ← serializeCells pageSize address next rest
      pure (bytes :: more, overflow ++ moreOverflow, next)

def layoutLeaf (pageSize number : Nat) (leading : List UInt8) (next : Nat)
    (cells : List Cell) (address : Nat → Nat := id) : Except Error (Page × List Page × Nat) := do
  let (cellBytes, overflow, next) ← serializeCells pageSize address next cells
  let page ← layoutPage pageSize number leading 13 none cellBytes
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
      match layoutPage pageSize number leading 5 (some rightChild) cellBytes with
      | .ok p => pure p
      | .error _ => throw .tooManyLeaves

def lastKey? : List Cell → Option Int64
  | [] => none
  | [cell] => some cell.key
  | _ :: rest => lastKey? rest

partial def layoutLeaves (pageSize start next : Nat) (address : Nat → Nat) : List (List Cell) → Except Error (List Page × List Page × Nat)
  | [] => pure ([], [], next)
  | chunk :: rest => do
      let number := address start
      let (page, overflow, next) ← layoutLeaf pageSize number [] next chunk address
      let (pages, moreOverflow, next) ← layoutLeaves pageSize (start + 1) next address rest
      pure (page :: pages, overflow ++ moreOverflow, next)

/-- Descriptors carry the subtree maximum, including for the rightmost
child whose key is not serialized on the parent page. -/
abbrev Child := Nat × Int64

/-- A child becomes a separator only when another child follows. Leave
two children together at the tail if the last would form a unary page. -/
def groupChildren (pageSize : Nat) (children : List Child) : List (List Child) := Id.run do
  let mut groups := []
  let mut current : List Child := []
  let mut used := 12
  for child in children do
    if let prev :: _ := current then
      let size := 2 + (interiorCellBytes prev.1 prev.2).length
      if used + size > pageSize then
        groups := current :: groups
        current := []
        used := 12
      else
        used := used + size
    current := child :: current
  groups := match current, groups with
    | [last], (prev :: rest) :: earlier => [last, prev] :: rest :: earlier
    | _, _ => current :: groups
  return groups.reverse.map List.reverse

/-- Build complete levels bottom-up. All children at each step have equal
height. Page one alone may need a unary root because of its file header. -/
def layoutParents (pageSize root : Nat) (leading : List UInt8) (address : Nat → Nat) :
    Nat → Nat → List Child → Except Error Plan
  | 0, _, _ => .error .tooManyLeaves
  | fuel + 1, next, children => do
      match layoutInterior pageSize root leading children with
      | .ok page => pure ⟨root, next, [page]⟩
      | .error .tooManyLeaves =>
          let groups := groupChildren pageSize children
          let level ← groups.zipIdx.mapM fun (group, idx) => do
            if group.length < 2 then throw .emptyInterior
            let some last := group.getLast? | throw .emptyInterior
            let page ← layoutInterior pageSize (address (next + idx)) [] group
            pure (page, (page.number, last.2))
          let plan ← layoutParents pageSize root leading address fuel (next + level.length) (level.map Prod.snd)
          pure { plan with pages := plan.pages ++ level.map Prod.fst }
      | .error err => throw err

/-- Allocate leaves at `childStart`, then overflow, then intermediate
levels. Root and childStart are ordinals. The caller supplies an injective
address function fixing page one and reserves the root separately. -/
def encode (pageSize root childStart : Nat) (leading : List UInt8) (cells : List Cell)
    (address : Nat → Nat := id) : Except Error Plan := do
  if fitsLeaf pageSize leading.length cells then
    let overflowStart := max (root + 1) childStart
    let (page, overflow, next) ← layoutLeaf pageSize (address root) leading overflowStart cells address
    pure ⟨page.number, next, page :: overflow⟩
  else
    let leafChunks ← packLeaves pageSize cells
    let overflowStart := childStart + leafChunks.length
    let (leaves, overflow, next) ← layoutLeaves pageSize childStart overflowStart address leafChunks
    let children ← leafChunks.zipIdx.mapM fun (chunk, index) => do
      let key ← match lastKey? chunk with
        | some key => pure key
        | none => throw .emptyInterior
      pure (address (childStart + index), key)
    let parents ← layoutParents pageSize (address root) leading address 19 next children
    pure { parents with pages := parents.pages ++ leaves ++ overflow }

end Silmaril.Formats.Sqlite.BTree.Rowid.Write
