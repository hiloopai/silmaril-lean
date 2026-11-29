module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.ListPath.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Rows.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Rows.Defs

/-! Original addressed leaf streams and bounded occurrence windows.
Only repetitions at or above a shared wrapper delimit its occurrences. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences

open RecursiveSchema (Location)
open RecursiveSchema.ListPath.Rows (Atom signedCell signedWord)
open RecursiveSchema.Chunk (Word)
open Repeated.Rows (Point)
open Arrow.RecursiveSchema.Batch.Rows (Value Row)

@[expose] public section

structure Addressed (Payload : Type := Word) where
  point : Point
  atom : Atom Payload
  deriving DecidableEq, Repr

structure Tape (Payload : Type := Word) where
  slots : Array (Addressed Payload)
  finish : Point

def addressedPage {Payload : Type} (column : RecursiveSchema.Chunk.Address) (ordinal byte first : Nat)
    (atoms : List (Atom Payload)) : List (Addressed Payload) :=
  (atoms.zipIdx first).map fun (atom, slot) => ⟨⟨column, ordinal, byte, slot⟩, atom⟩

def addressed {P : Type} (carrier : RecursiveSchema.ListPath.Chunk.Carrier P)
    (original : RecursiveSchema.ListPath.Chunk.Observation) : List Addressed :=
  (original.pages.zipIdx original.dictionary.isSome.toNat).flatMap fun (page, ordinal) =>
    addressedPage carrier.address ordinal page.frame.header.start page.start.slots page.decoded.atoms

def Tape.ofRead {P : Type} (carrier : RecursiveSchema.ListPath.Chunk.Carrier P)
    (original : RecursiveSchema.ListPath.Chunk.Observation) : Tape :=
  ⟨(addressed carrier original).toArray,
    ⟨carrier.address, original.frames.length, carrier.span.stop, original.stop.slots⟩⟩

def Tape.atoms {Payload : Type} (tape : Tape Payload) : List (Atom Payload) :=
  tape.slots.toList.map (·.atom)

def mapAtom {α β : Type} (convert : α → β) (atom : Atom α) : Atom β :=
  ⟨atom.repetition, atom.definition, atom.word.map convert⟩

/-- Lift a leaf payload while keeping the original frame and slot coordinates. -/
def Tape.mapPayload {α β : Type} (convert : α → β) (tape : Tape α) : Tape β :=
  ⟨tape.slots.map (fun entry => ⟨entry.point, mapAtom convert entry.atom⟩), tape.finish⟩

inductive Boundary where
  | slot (point : Point)
  | end (point : Point)
  deriving DecidableEq, Repr

def Boundary.point : Boundary → Point
  | .slot point | .end point => point

def Tape.boundary {Payload : Type} (tape : Tape Payload) (index : Nat) : Boundary :=
  match tape.slots[index]? with
  | some entry => .slot entry.point
  | none => .end tape.finish

structure Slice (Payload : Type := Word) where
  tape : Tape Payload
  start : Nat
  stop : Nat
  ordered : start ≤ stop
  within : stop ≤ tape.slots.size

def Tape.full {Payload : Type} (tape : Tape Payload) : Slice Payload :=
  ⟨tape, 0, tape.slots.size, Nat.zero_le _, Nat.le_refl _⟩

def Slice.empty {Payload : Type} (slice : Slice Payload) : Bool := slice.start == slice.stop

def Slice.boundary {Payload : Type} (slice : Slice Payload) : Boundary := slice.tape.boundary slice.start

def Slice.first {Payload : Type} (slice : Slice Payload) : Option (Addressed Payload) :=
  if slice.start < slice.stop then slice.tape.slots[slice.start]? else none

/-- Advance only over slots from proper descendant continuations.
The bound counts remaining slots in the same original leaf window. -/
def seek {Payload : Type} (tape : Tape Payload) (depth : Nat) (start : Nat) :
    (remaining : Nat) → {stop : Nat // start ≤ stop ∧ stop ≤ start + remaining}
  | 0 => ⟨start, Nat.le_refl _, Nat.le_refl _⟩
  | remaining + 1 =>
    if (tape.slots[start]?.any (fun entry => depth < entry.atom.repetition)) then
      let ⟨stop, low, high⟩ := seek tape depth (start + 1) remaining
      ⟨stop, by omega, by omega⟩
    else ⟨start, Nat.le_refl _, by omega⟩
termination_by n => n

/-- Split one occurrence at the current wrapper depth. The suffix is
retained as a view of the same tape, so its boundary remains original. -/
def Slice.take {Payload : Type} (slice : Slice Payload) (depth : Nat) : Option (Slice Payload × Slice Payload) :=
  if valid : slice.start < slice.stop then
    let next := seek slice.tape depth (slice.start + 1) (slice.stop - (slice.start + 1))
    have low := next.property.1
    have high := next.property.2
    some (⟨slice.tape, slice.start, next.val, by omega, by have := slice.within; omega⟩,
      ⟨slice.tape, next.val, slice.stop, by omega, slice.within⟩)
  else none

structure Position where
  row : Nat
  /-- Inmost occurrence first, for constant-time descent. -/
  repeated : List (Location × Nat) := []
  deriving DecidableEq, Repr

inductive Marker where
  | null
  | empty
  | present
  deriving DecidableEq, Repr

inductive Fault where
  | presence (position : Position) (site : Location) (left right : Boundary) (expected actual : Marker)
  | cardinality (position : Position) (site : Option Location) (present absent : Boundary)
  | atom (position : Position) (site : Location) (atSlot : Boundary)
  | depth (position : Position) (site : Location)
  | occurrences (position : Position) (site : Location)
  | shape (position : Position)
  | slots (actual : Nat)
  | rows (expected actual : Nat)
  | projection
  | provenance
  deriving DecidableEq, Repr

def Fault.shared : Fault → Prop
  | .presence .. | .cardinality .. => True
  | _ => False

def fieldLocation {K : Type} : Repeated.Field K → Location
  | .leaf plan => plan.site.location
  | .group site _ | .list site _ _ => site.location

/-- Descendant widths indexed by original declaration ordinal. Compute once
from the compiler paths before walking or projecting any row. -/
def widths {K : Type} (declarationCount : Nat) (leaves : Array (LeafPlan K)) : Array Nat :=
  leaves.foldl (fun counts leaf =>
    leaf.path.ancestors.foldl (fun next ancestor => next.modify ancestor.site.location.ordinal (· + 1))
      (counts.modify leaf.path.site.location.ordinal (· + 1))) (Array.replicate (declarationCount + 1) 0)

def width {K : Type} (widths : Array Nat) (field : Repeated.Field K) : Nat :=
  widths[(fieldLocation field).ordinal]?.getD 0

/-- Leaf typing and container representation are supplied by the native
reader profile. Occurrence boundaries and level transitions stay shared. -/
structure Cells (K Payload Value : Type) where
  read : K → Option Payload → Option (Option Value)
  write : K → Option Value → Option Payload
  struct : List (Option Value) → Value
  list : List (Option Value) → Value
  structCells : Value → Option (List (Option Value))
  listCells : Value → Option (List (Option Value))

def signedCells : Cells RecursiveSchema.Kind Word Value where
  read := signedCell
  write := signedWord
  struct := .struct
  list := .list
  structCells := Arrow.RecursiveSchema.Batch.Rows.Value.structCells
  listCells := Arrow.RecursiveSchema.Batch.Rows.Value.listCells

end

variable {K Payload ValueType : Type}

private def slotMarker (position : Position) (site : Location) (base : Nat) (nullable list : Bool)
    (slice : Slice Payload) : Except Fault Marker := do
  let failure := Fault.atom position site slice.boundary
  let some first := slice.first | throw failure
  let present := base + nullable.toNat
  let oneMarker := slice.start + 1 == slice.stop && first.atom.word.isNone
  if nullable && first.atom.definition == base then
    if oneMarker then return .null else throw failure
  else if list && first.atom.definition == present then
    if oneMarker then return .empty else throw failure
  else if present + list.toNat ≤ first.atom.definition then
    return .present
  else throw failure

/-- Share only the marker at this original schema node. Slots below this
occurrence are left to the individual descendant cursors. -/
private def commonMarker (position : Position) (site : Location) (base : Nat) (nullable list : Bool)
    (columns : List (Slice Payload)) : Except Fault Marker := do
  let first :: rest := columns | throw (.shape position)
  let expected ← slotMarker position site base nullable list first
  for other in rest do
    let actual ← slotMarker position site base nullable list other
    if actual ≠ expected then throw (.presence position site first.boundary other.boundary expected actual)
  return expected

/-- Advance each participating leaf once. The first column determines
which direction to report when one cursor has reached its boundary. -/
private def takeTogether (position : Position) (site : Option Location) (depth : Nat)
    (columns : List (Slice Payload)) : Except Fault (Option (List (Slice Payload) × List (Slice Payload))) := do
  let first :: rest := columns | throw (.shape position)
  match first.take depth with
  | none =>
    if let some present := rest.find? (fun slice => !slice.empty) then
      throw (.cardinality position site present.boundary first.boundary)
    return none
  | some (head, tail) =>
    let others ← rest.mapM fun other =>
      match other.take depth with
      | some pieces => .ok pieces
      | none => .error (.cardinality position site first.boundary other.boundary)
    return some (head :: others.map Prod.fst, tail :: others.map Prod.snd)

private def buildFields (read : Repeated.Field K → List (Slice Payload) → Except Fault (Option ValueType))
    (widths : Array Nat) (position : Position) : List (Repeated.Field K) → List (Slice Payload) → Except Fault (List (Option ValueType))
  | [], columns => if columns.isEmpty then .ok [] else .error (.shape position)
  | first :: tail, columns => do
    let (selected, rest) := columns.splitAt (width widths first)
    let value ← read first selected
    return value :: (← buildFields read widths position tail rest)

private def buildElements (read : Position → List (Slice Payload) → Except Fault (Option ValueType))
    (position : Position) (site wrapper : Location) (depth : Nat) :
    Nat → Nat → List (Slice Payload) → List (Option ValueType) → Except Fault (List (Option ValueType))
  | 0, _, columns, reversed =>
    if columns.all Slice.empty then .ok reversed.reverse else .error (.occurrences position site)
  | remaining + 1, ordinal, columns, reversed => do
    let child := { position with repeated := (wrapper, ordinal) :: position.repeated }
    match ← takeTogether child (some site) depth columns with
    | none => return reversed.reverse
    | some (selected, rest) =>
      let value ← read child selected
      buildElements read position site wrapper depth remaining (ordinal + 1) rest (value :: reversed)

private def buildField (model : Cells K Payload ValueType) (widths : Array Nat) (slotBudget : Nat) :
    Nat → Position → Nat → Nat → Repeated.Field K → List (Slice Payload) → Except Fault (Option ValueType)
  | 0, position, _, _, field, _ => .error (.depth position (fieldLocation field))
  | fuel + 1, position, depth, base, field, columns => do
    match field with
    | .leaf plan =>
      let [slice] := columns | throw (.shape position)
      let failure := Fault.atom position plan.site.location slice.boundary
      let some first := slice.first | throw failure
      if slice.stop ≠ slice.start + 1 then throw failure
      if plan.site.nullable && first.atom.definition == base && first.atom.word.isNone then return none
      if first.atom.definition ≠ base + plan.site.nullable.toNat then throw failure
      let some value := model.read plan.kind first.atom.word | throw failure
      return value
    | .group site children =>
      match ← commonMarker position site.location base site.nullable false columns with
      | .null => return none
      | .empty => throw (.shape position)
      | .present =>
        let read := buildField model widths slotBudget fuel position depth (base + site.nullable.toNat)
        return some (model.struct (← buildFields read widths position children columns))
    | .list site wrapper child =>
      match ← commonMarker position site.location base site.nullable true columns with
      | .null => return none
      | .empty => return some (model.list [])
      | .present =>
        let read := fun atChild => buildField model widths slotBudget fuel atChild (depth + 1)
          (base + site.nullable.toNat + 1) child
        return some (model.list (← buildElements read position site.location wrapper (depth + 1) slotBudget 0 columns []))

private def buildRows (model : Cells K Payload ValueType) (widths : Array Nat) (slotBudget fuel : Nat) (fields : List (Repeated.Field K)) (expected : Nat) :
    Nat → Nat → List (Slice Payload) → List (List (Option ValueType)) → Except Fault (List (List (Option ValueType)))
  | 0, _, columns, reversed =>
    if columns.all Slice.empty then .ok reversed.reverse else .error (.rows expected (expected + 1))
  | remaining + 1, ordinal, columns, reversed => do
    let position : Position := ⟨ordinal, []⟩
    let some (selected, rest) ← takeTogether position none 0 columns | throw (.rows expected ordinal)
    let row ← buildFields (buildField model widths slotBudget fuel position 0 0) widths position fields selected
    buildRows model widths slotBudget fuel fields expected remaining (ordinal + 1) rest (row :: reversed)

public def assembleFor (model : Cells K Payload ValueType) (widths : Array Nat)
    (slotBudget depth : Nat) (fields : List (Repeated.Field K))
    (expected : Nat) (columns : Array (Tape Payload)) : Except Fault (List (List (Option ValueType))) :=
  buildRows model widths slotBudget depth fields expected expected 0 (columns.toList.map Tape.full) []

@[expose] public def assemble (widths : Array Nat) (slotBudget depth : Nat) (fields : List Repeated.Field)
    (expected : Nat) (columns : Array Tape) : Except Fault (List Row) :=
  assembleFor signedCells widths slotBudget depth fields expected columns

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences
