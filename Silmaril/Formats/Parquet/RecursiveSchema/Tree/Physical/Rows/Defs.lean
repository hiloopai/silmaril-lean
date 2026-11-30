module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs

/-! Native typed rows reconstructed from the original Physical Tree leaves. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows

open RecursiveSchema.ListPath.Rows (Atom)
open Occurrences (Boundary Fault Tape mapAtom)
open Occurrences.Plain (atoms)

@[expose] public section

inductive Payload where
  | mixed (value : Mixed.Rows.Payload)
  | byteArray (value : Bytes)
  deriving DecidableEq

def Payload.kind : Payload → Kind
  | .mixed (.boolean _) => .mixed .boolean
  | .mixed (.signed (.int32 _)) => .mixed (.signed .int32)
  | .mixed (.signed (.int64 _)) => .mixed (.signed .int64)
  | .byteArray _ => .byteArray

/-- Native logical cells use opaque byte strings. The original levels
represent absence, so a leaf containing empty bytes remains present. -/
inductive Value where
  | leaf (value : Payload)
  | struct (fields : List (Option Value))
  | list (elements : List (Option Value))

abbrev Row := List (Option Value)

structure Observation where
  rowCount : Nat
  rows : List Row

def cells : Occurrences.Cells Kind Payload Value where
  read
    | kind, some value => if value.kind = kind then some (some (.leaf value)) else none
    | _, none => none
  write
    | kind, some (.leaf value) => if value.kind = kind then some value else none
    | _, _ => none
  struct := .struct
  list := .list
  structCells
    | .struct fields => some fields
    | _ => none
  listCells
    | .list elements => some elements
    | _ => none

variable {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
variable {group column width : Nat} {leaf : LeafPlan Kind}

def tape : (carrier : Carrier snapshot width group column leaf) → carrier.Observation → Tape Payload
  | .mixed _ original, observed => (Mixed.Rows.tape original observed).mapPayload Payload.mixed
  | .byteArray _ original, observed =>
    Occurrences.Plain.tape Payload.byteArray (Repeated.PlainLeaf.Chunk.addressFor (binaryPlan leaf) group column)
      original.span observed

/-- Original decoded levels and typed values in their physical order. -/
def originalAtoms : (carrier : Carrier snapshot width group column leaf) → carrier.Observation → List (Atom Payload)
  | .mixed _ original, observed => (Mixed.Rows.originalAtoms original observed).map (mapAtom Payload.mixed)
  | .byteArray .., observed => observed.pages.flatMap (fun page => atoms Payload.byteArray page.decoded)

def OriginalBoundary : (carrier : Carrier snapshot width group column leaf) → carrier.Observation → Boundary → Prop
  | .mixed _ original, observed, boundary => Mixed.Rows.OriginalBoundary original observed boundary
  | .byteArray _ original, observed, boundary =>
    Occurrences.Plain.OriginalBoundary Payload.byteArray
      (Repeated.PlainLeaf.Chunk.addressFor (binaryPlan leaf) group column) original.span observed boundary

def tapes {compiled : Compiled limits snapshot} {caps : Limits} (input : GroupLeaves compiled caps group) :
    Array (Tape Payload) :=
  (input.leaves.map (fun leaf => tape leaf.bound.carrier leaf.observation)).toArray

def schemaWidths (compiled : Compiled limits snapshot) : Array Nat :=
  Occurrences.widths compiled.declarations.length compiled.leaves

inductive Error where
  | leaf (group : Nat) (original : Physical.Error)
  | join (group : Nat) (original : Fault)
  deriving DecidableEq, Repr

structure Checked (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) where
  input : GroupLeaves compiled caps group
  observation : Observation
  original : readGroupLeaves compiled caps group = .ok input
  count : observation.rowCount = input.admission.value.numRows.toNat
  exact : Tree.Rows.JoinedRows cells (schemaWidths compiled) caps.rows.maxSlots limits.maxSchemaDepth
    compiled.schema.fields observation.rowCount (tapes input) observation.rows

def readGroupChecked (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) :
    Except Error (Checked compiled caps group) := do
  match original : readGroupLeaves compiled caps group with
  | .error cause => .error (.leaf group cause)
  | .ok input =>
    let count := input.admission.value.numRows.toNat
    let ⟨rows, exact⟩ ←
      (Tree.Rows.joinFor cells (schemaWidths compiled) caps.rows.maxSlots limits.maxSchemaDepth
        compiled.schema.fields count (tapes input)).mapError (fun failure => .join group failure.val)
    return ⟨input, ⟨count, rows⟩, original, rfl, exact⟩

def readGroup (compiled : Compiled limits snapshot) (caps : Limits) (group : Nat) : Except Error Observation :=
  (readGroupChecked compiled caps group).map Checked.observation

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows
