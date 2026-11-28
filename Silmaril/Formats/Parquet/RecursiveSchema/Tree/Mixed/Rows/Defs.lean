module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Defs

/-! Checked typed rows from the original mixed Tree leaf carriers. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

open RecursiveSchema.Chunk (Word Address)
open RecursiveSchema.ListPath.Rows (Atom)
open Occurrences (Addressed Tape Fault Boundary addressedPage)

@[expose] public section

inductive Payload where
  | boolean (value : Bool)
  | signed (word : Word)
  deriving DecidableEq, Repr

inductive Value where
  | boolean (value : Bool)
  | int32 (value : Int32)
  | int64 (value : Int64)
  | struct (children : List (Option Value))
  | list (elements : List (Option Value))
  deriving BEq, Repr

abbrev Cell := Option Value
abbrev Row := List Cell

structure Observation where
  rowCount : Nat
  rows : List Row
  deriving BEq, Repr

def cells : Occurrences.Cells Kind Payload Value where
  read
    | .boolean, some (.boolean flag) => some (some (.boolean flag))
    | .signed .int32, some (.signed (.int32 value)) => some (some (.int32 value))
    | .signed .int64, some (.signed (.int64 value)) => some (some (.int64 value))
    | _, _ => none
  write
    | .boolean, some (.boolean flag) => some (.boolean flag)
    | .signed .int32, some (.int32 value) => some (.signed (.int32 value))
    | .signed .int64, some (.int64 value) => some (.signed (.int64 value))
    | _, _ => none
  struct := .struct
  list := .list
  structCells
    | .struct children => some children
    | _ => none
  listCells
    | .list elements => some elements
    | _ => none

def signedAtom (atom : Atom) : Atom Payload :=
  ⟨atom.repetition, atom.definition, atom.word.map .signed⟩

def booleanAtoms (decoded : Boolean.Chunk.Decoded) : List (Atom Payload) :=
  ListPath.Chunk.atoms (decoded.repetitions.zip decoded.definitions) (decoded.values.map (·.map .boolean))

variable {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
variable {group column width : Nat} {leaf : LeafPlan Kind}

def signedTape (carrier : ListPath.Chunk.Carrier ListPath.Shape) (observed : ListPath.Chunk.Observation) :
    Tape Payload :=
  let original := Tape.ofRead carrier observed
  ⟨original.slots.map (fun slot => ⟨slot.point, signedAtom slot.atom⟩), original.finish⟩

def booleanAddressed (address : Address) (observed : Boolean.Chunk.Observation) : List (Addressed Payload) :=
  observed.pages.zipIdx.flatMap fun (page, ordinal) =>
    addressedPage address ordinal page.frame.header.start page.start.slots (booleanAtoms page.decoded)

def booleanTape (address : Address) (span : Footer.Span) (observed : Boolean.Chunk.Observation) : Tape Payload :=
  ⟨(booleanAddressed address observed).toArray, ⟨address, observed.pages.length, span.stop, observed.stop.slots⟩⟩

def tape : (carrier : Carrier snapshot width group column leaf) → carrier.Observation → Tape Payload
  | .signed _ original _, observed => signedTape original.carrier observed
  | .boolean _ original, observed =>
    booleanTape (Boolean.Chunk.addressFor (booleanPlan leaf) group column) original.span observed

/-- Payload projection of the actual decoders, retaining the original
page order and every typed slot. -/
def originalAtoms : (carrier : Carrier snapshot width group column leaf) → carrier.Observation → List (Atom Payload)
  | .signed .., observed => observed.atoms.map signedAtom
  | .boolean .., observed => observed.pages.flatMap (booleanAtoms ∘ Boolean.Chunk.ObservedPage.decoded)

/-- A refused boundary names an original page and local slot, or the
exclusive end of the original chunk. Dictionary frame ordinals count for
signed leaves. -/
def OriginalBoundary : (carrier : Carrier snapshot width group column leaf) →
    carrier.Observation → Boundary → Prop
  | .signed _ original _, observed, .slot point =>
    ∃ page ordinal localSlot atom, observed.pages[ordinal]? = some page ∧
      page.decoded.atoms[localSlot]? = some atom ∧
      point = ⟨original.carrier.address, observed.dictionary.isSome.toNat + ordinal,
        page.frame.header.start, page.start.slots + localSlot⟩
  | .signed _ original _, observed, .end point =>
    point = ⟨original.carrier.address, observed.frames.length, original.span.stop, observed.stop.slots⟩
  | .boolean _ _, observed, .slot point =>
    ∃ page ordinal localSlot atom, observed.pages[ordinal]? = some page ∧
      (booleanAtoms page.decoded)[localSlot]? = some atom ∧
      point = ⟨Boolean.Chunk.addressFor (booleanPlan leaf) group column, ordinal,
        page.frame.header.start, page.start.slots + localSlot⟩
  | .boolean _ original, observed, .end point =>
    point = ⟨Boolean.Chunk.addressFor (booleanPlan leaf) group column, observed.pages.length,
      original.span.stop, observed.stop.slots⟩

def tapes {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits}
    (input : GroupLeaves compiled caps group) : Array (Tape Payload) :=
  (input.leaves.map (fun leaf => tape leaf.bound.carrier leaf.observation)).toArray

def schemaWidths (compiled : Compiled limits snapshot) : Array Nat :=
  Occurrences.widths compiled.declarations.length compiled.leaves

inductive Error where
  | leaf (original : Mixed.Error)
  | join (original : Fault)
  deriving DecidableEq, Repr

structure Checked (compiled : Compiled limits snapshot) (caps : Tree.Rows.Limits) (group : Nat) where
  input : GroupLeaves compiled caps group
  observation : Observation
  original : readGroupLeaves compiled caps group = .ok input
  count : observation.rowCount = input.admission.value.numRows.toNat
  exact : Tree.Rows.JoinedRows cells (schemaWidths compiled) caps.maxSlots limits.maxSchemaDepth
    compiled.schema.fields observation.rowCount (tapes input) observation.rows

def readGroupChecked (compiled : Compiled limits snapshot) (caps : Tree.Rows.Limits) (group : Nat) :
    Except Error (Checked compiled caps group) := do
  match original : readGroupLeaves compiled caps group with
  | .error cause => .error (.leaf cause)
  | .ok input =>
    let count := input.admission.value.numRows.toNat
    let ⟨rows, exact⟩ ←
      (Tree.Rows.joinFor cells (schemaWidths compiled) caps.maxSlots limits.maxSchemaDepth
        compiled.schema.fields count (tapes input)).mapError (.join ∘ Subtype.val)
    return ⟨input, ⟨count, rows⟩, original, rfl, exact⟩

def readGroup (compiled : Compiled limits snapshot) (caps : Tree.Rows.Limits) (group : Nat) :
    Except Error Observation :=
  (readGroupChecked compiled caps group).map Checked.observation

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows
