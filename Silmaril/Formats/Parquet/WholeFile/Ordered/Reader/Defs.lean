module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Defs

/-! An executable reader for the ordered flat PLAIN relation.

`openFile` checks the snapshot and binds every footer leaf, in footer order, to
the schema position with the same ordinal. A leaf that is not a flat PLAIN
INT32 or BYTE_ARRAY leaf is rejected; nothing is skipped or reordered.
`readGroup` reads every leaf chunk of one footer group with the existing PLAIN
callbacks and checks that each column has the group's footer row count.
`readFile` reads every footer group in order. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.WholeFile.Ordered

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.Int32ByteArrayGroup

/-- Sequence a dependent family of results, failing at the first error. -/
def sequenceFin {ε : Type} : {n : Nat} → {β : Fin n → Type} →
    ((i : Fin n) → Except ε (β i)) → Except ε ((i : Fin n) → β i)
  | 0, _, _ => .ok fun i => i.elim0
  | _ + 1, β, f => do
    let head ← f 0
    let tail ← sequenceFin fun i => f i.succ
    pure (Fin.cases (motive := β) head tail)

/-- A schema position bound to its footer leaf. -/
structure Bound (snapshot : Snapshot.Checked) where
  column : String × Kind
  binding : FlatColumn.Binding snapshot (selection column)

inductive Error where
  | fileByteLimit (maximum actual : Nat)
  | snapshot (reason : Snapshot.Error Unit)
  | nonFlatSchema
  | unsupportedLeaf (ordinal : Nat)
  | bind (ordinal : Nat) (reason : FlatColumn.BindError)
  | position (ordinal actual : Nat)
  | groupIndex (group : Nat)
  | int32 (group ordinal : Nat) (reason : FlatColumn.Error FlatScan.AdapterError)
  | byteArray (group ordinal : Nat) (reason : FlatColumn.Error Plain.ByteArray.File.PageError)
  | alignment (group : Nat)
  deriving DecidableEq, Repr

/-- The supported kind of a flat leaf, if any. -/
def leafKind (leaf : Footer.SchemaElement) : Option Kind := do
  let layout ← match leaf.repetition with
    | some .required => some FlatColumn.Layout.required
    | some .optional => some .optional
    | _ => none
  match leaf.physicalType with
  | some .int32 => some (.int32 layout)
  | some .byteArray => some (.byteArray layout)
  | _ => none

/-- Bind footer leaf `ordinal` by its own name, kind and nullability, and
require that the binding resolves to that same leaf. -/
def bindLeaf (snapshot : Snapshot.Checked) (ordinal : Nat) (leaf : Footer.SchemaElement) :
    Except Error (Bound snapshot) := do
  let some kind := leafKind leaf | throw (.unsupportedLeaf ordinal)
  let binding ← (FlatColumn.bindColumn snapshot (selection (leaf.name, kind))).mapError (.bind ordinal)
  if binding.columnOrdinal = ordinal then pure ⟨(leaf.name, kind), binding⟩
  else throw (.position ordinal binding.columnOrdinal)

structure Checked where
  snapshot : Snapshot.Checked
  root : Footer.SchemaElement
  leaves : List Footer.SchemaElement
  shape : snapshot.metadata.schema = root :: leaves
  flat : root.numChildren = some (leaves.length : Int)
  bound : List (Bound snapshot)
  boundLength : bound.length = leaves.length
  positions : ∀ (i : Nat) (h : i < bound.length), bound[i].binding.columnOrdinal = i

def Checked.schema (checked : Checked) : Scan.Schema String Kind :=
  ⟨checked.bound.length, fun i => (checked.bound.get i).column⟩

def Checked.binding (checked : Checked) (i : Fin checked.schema.width) :
    FlatColumn.Binding checked.snapshot (selection (checked.schema.kind i)) :=
  (checked.bound.get i).binding

def openFile (limits : Limits) (source : Silmaril.Formats.Bytes) : Except Error Checked := do
  if limits.maxFileBytes < source.length then throw (.fileByteLimit limits.maxFileBytes source.length)
  let snapshot ← (Snapshot.check limits.snapshot source).mapError .snapshot
  match shape : snapshot.metadata.schema with
  | [] => throw .nonFlatSchema
  | root :: leaves =>
    if flat : root.numChildren = some (leaves.length : Int) then
      let bound ← leaves.zipIdx.mapM fun (leaf, ordinal) => bindLeaf snapshot ordinal leaf
      if ordered : bound.length = leaves.length ∧
          ∀ (i : Nat) (h : i < bound.length), bound[i].binding.columnOrdinal = i then
        pure ⟨snapshot, root, leaves, shape, flat, bound, ordered.1, ordered.2⟩
      else throw .nonFlatSchema
    else throw .nonFlatSchema

/-- Read one leaf chunk of one group with the PLAIN callback for its kind. -/
def Bound.read {snapshot : Snapshot.Checked} (limits : Limits) (index : Nat) :
    (bound : Bound snapshot) → Except Error (List (Option (Value bound.column.2)))
  | ⟨(_, .int32 layout), binding⟩ =>
    (FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
      (decodeInt32 limits layout) index).mapError (.int32 index binding.columnOrdinal)
  | ⟨(_, .byteArray layout), binding⟩ =>
    (FlatColumn.readColumn binding limits.column Plain.ByteArray.File.policy
      (decodeByteArray limits layout) index).mapError (.byteArray index binding.columnOrdinal)

/-- Read every leaf of footer group `index`, aligned to the footer row count. -/
def Checked.readGroup (checked : Checked) (limits : Limits) (index : Nat) :
    Except Error (Scan.Columns checked.schema Value) := do
  let some group := checked.snapshot.groupAt index | throw (.groupIndex index)
  let rows := group.numRows.toNat
  let values ← sequenceFin (β := fun i => List (Option (Value (checked.schema.kind i).2)))
    fun i => (checked.bound.get i).read limits index
  if aligned : ∀ i, (values i).length = rows then pure ⟨rows, values, aligned⟩
  else throw (.alignment index)

def readFile (limits : Limits) (source : Silmaril.Formats.Bytes) :
    Except Error (Scan.Observation String Value) := do
  let checked ← openFile limits source
  let groups ← (List.range checked.snapshot.groupCount).mapM (checked.readGroup limits)
  pure ⟨checked.schema, (groups.map AlignedColumns.toRows).flatten⟩

end Silmaril.Formats.Parquet.WholeFile.Ordered
