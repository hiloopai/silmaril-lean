module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Schema.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms

/-! Checked canonical Physical Tree files with unindexed UNCOMPRESSED
PLAIN V1 pages and opaque BYTE_ARRAY leaves. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer

open Arrow.RecursiveSchema hiding Limits
open Repeated.Writer
open ListPath.Writer (ValueEncoding)
open Tree.Writer (checked require)
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows (Payload)

@[expose] public section

abbrev Observation := Arrow.RecursiveSchema.Batch.Rows.Observation Rows.Value
abbrev Error := Tree.Writer.Error Rows.Error
abbrev Output := Tree.Writer.Output
abbrev WrittenGroup := Tree.Writer.WrittenGroup Kind Payload

structure Limits where
  tree : Tree.Writer.Limits := {}
  values : Plain.ByteArray.Limits := ({} : Physical.Limits).values

def Limits.reader (limits : Limits) : Physical.Limits :=
  ⟨limits.tree.reader, limits.values⟩

structure Input where
  schema : Arrow.RecursiveSchema.Schema Binary.Kind
  groups : List Observation
  checksum : Bool := false

instance : Schema.PlanKind Binary.Kind where
  fieldType
    | .binary => .byteArray
    | .boolean => .ordinary .boolean
    | .wire kind => .ordinary (.wire kind)
  canonicalListNames := true

def byteArrays (values : List Payload) : List Bytes :=
  values.filterMap fun
    | .byteArray value => some value
    | .mixed _ => none

def mixedValues (values : List Payload) : List Mixed.Rows.Payload :=
  values.filterMap fun
    | .mixed value => some value
    | .byteArray _ => none

def values (limits : Plain.ByteArray.Limits) : Kind → ValueEncoding Payload
  | .byteArray =>
    ⟨Plain.ByteArray.measure limits ∘ byteArrays, fun | .byteArray _ => true | .mixed _ => false,
      Bytes.ofList ∘ Plain.ByteArray.wire ∘ byteArrays⟩
  | .mixed kind =>
    let codec := Mixed.Writer.values kind
    ⟨codec.measure ∘ mixedValues, fun | .mixed value => codec.accepts value | .byteArray _ => false,
      codec.encode ∘ mixedValues⟩

def repetitions (leaf : LeafPlan Kind) : Nat :=
  match leaf.path.kind with
  | .byteArray => (binaryPlan leaf).maxRepetition
  | .mixed kind => Mixed.Writer.repetitions (mixedPlan leaf kind)

def definitions (leaf : LeafPlan Kind) : Nat :=
  match leaf.path.kind with
  | .byteArray => (binaryPlan leaf).maxDefinition
  | .mixed kind => Mixed.Writer.definitions (mixedPlan leaf kind)

def encoding (limits : Limits) : Tree.Writer.Encoding Kind Payload Rows.Value :=
  ⟨Rows.cells, repetitions, definitions, values limits.values⟩

abbrev Construction (limits : Limits) (input : Input) :=
  Tree.Writer.ConstructionFor (encoding limits) Rows.Events.leafKind limits.tree input.schema input.groups input.checksum

abbrev Built (limits : Limits) (input : Input) :=
  Tree.Writer.BuiltFor (encoding limits) Rows.Events.leafKind limits.tree input.schema input.groups input.checksum

def build (limits : Limits) (input : Input) : Except Error (Built limits input) :=
  Tree.Writer.buildFor (encoding limits) Rows.Events.leafKind limits.tree input.schema input.groups input.checksum

def observation (batch : Rows.Observation) : Observation :=
  ⟨batch.rowCount, batch.rows⟩

def originalTraces {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled schemaLimits snapshot} {caps : Physical.Limits} {ordinal : Nat}
    (result : Rows.Checked compiled caps ordinal) : Tree.Rows.Projection.Traces Payload :=
  (result.input.leaves.map fun leaf => Rows.originalAtoms leaf.bound.carrier leaf.observation).toArray

abbrev GroupReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  Tree.Writer.GroupReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader)
    (observation ∘ Rows.Checked.observation) originalTraces

abbrev GroupsReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  Tree.Writer.GroupsReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader)
    (observation ∘ Rows.Checked.observation) originalTraces

structure Readback (limits : Limits) (input : Input) (output : Output) (groups : List WrittenGroup) : Prop where
  original : ∃ source,
    Physical.openFile limits.tree.schema.snapshot output.bytes = .ok source ∧ source.snapshot.bytes = output.bytes ∧
    Tree.Writer.declaration Rows.Events.leafKind source.schema = input.schema ∧
    source.snapshot.footer = output.footer ∧ source.snapshot.metadata = output.metadata ∧
    source.snapshot.groupCount = input.groups.length ∧ GroupsReadback limits source.schema 0 input.groups groups

structure Checked (limits : Limits) (input : Input) where
  built : Built limits input
  readback : Readback limits input built.output built.groups

end

mutual

private def sameValue : (actual expected : Rows.Value) → Option (PLift (actual = expected))
  | .leaf a, .leaf b => if h : a = b then some ⟨congrArg Rows.Value.leaf h⟩ else none
  | .struct a, .struct b => sameRow a b (congrArg Rows.Value.struct)
  | .list a, .list b => sameRow a b (congrArg Rows.Value.list)
  | _, _ => none
termination_by structural actual => actual

private def sameCell : (actual expected : Option Rows.Value) → Option (PLift (actual = expected))
  | none, none => some ⟨rfl⟩
  | some a, some b => (sameValue a b).map fun h => ⟨congrArg some h.down⟩
  | _, _ => none
termination_by structural actual => actual

-- The proof continuation is erased. Stack use follows value nesting depth.
private def sameRow {p : Prop} : (actual expected : Rows.Row) →
    (actual = expected → p) → Option (PLift p)
  | [], [], finish => some ⟨finish rfl⟩
  | a :: as, b :: bs, finish => do
    let ⟨head⟩ ← sameCell a b
    sameRow as bs (fun tail => finish (congrArg₂ List.cons head tail))
  | _, _, _ => none
termination_by structural actual => actual

end

private def sameRows (actual expected : List Rows.Row) : Option (PLift (actual = expected)) :=
  go actual expected id
where
  go : (as bs : List Rows.Row) → (as = bs → actual = expected) → Option (PLift (actual = expected))
    | [], [], finish => some ⟨finish rfl⟩
    | a :: as, b :: bs, finish => do
      let ⟨head⟩ ← sameRow a b id
      go as bs (fun tail => finish (congrArg₂ List.cons head tail))
    | _, _, _ => none

private def checkObservation :
    (actual expected : Observation) → Except Error (PLift (actual = expected))
  | ⟨n, actual⟩, ⟨m, expected⟩ => do
    let ⟨count⟩ ← require (n = m) .readbackMismatch
    let some ⟨rows⟩ := sameRows actual expected | throw .readbackMismatch
    return ⟨congrArg₂ Arrow.RecursiveSchema.Batch.Rows.Observation.mk count rows⟩

/-- Reopen the actual file and check its declaration, physical groups and
typed observations against the bounded construction. -/
public def certify (limits : Limits) (input : Input) (built : Built limits input) :
    Except Error (PLift (Readback limits input built.output built.groups)) := do
  let ⟨source, opened⟩ ← checked (Physical.openFile limits.tree.schema.snapshot built.output.bytes) .openReadback
  let ⟨same⟩ ← require (Schema.equalFor limits.tree.schema.snapshot.maxSchemaDepth
    (Tree.Writer.declaration Rows.Events.leafKind source.schema) input.schema = true) .readbackMismatch
  let ⟨original⟩ ← require (source.snapshot.footer = built.output.footer ∧
    source.snapshot.metadata = built.output.metadata ∧ source.snapshot.groupCount = input.groups.length)
    .readbackMismatch
  let ⟨groups⟩ ← Tree.Writer.readGroupsUsing checkObservation (Rows.readGroupChecked source.schema limits.reader)
    (observation ∘ Rows.Checked.observation) originalTraces 0 input.groups built.groups
  have bytes := (Snapshot.checkRecursive_exact source.original).2.1
  return ⟨source, opened, bytes, Schema.equalFor_exact same, original.1, original.2.1, original.2.2, groups⟩

@[expose] public section

def emitChecked (limits : Limits) (input : Input) : Except Error (Checked limits input) := do
  let built ← build limits input
  let ⟨readback⟩ ← certify limits input built
  return ⟨built, readback⟩

def emit (limits : Limits) (input : Input) : Except Error Output :=
  (emitChecked limits input).map (·.built.output)

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer
