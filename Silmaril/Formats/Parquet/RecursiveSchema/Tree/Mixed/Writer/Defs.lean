module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.Schema.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms

/-! Checked canonical mixed Parquet output with unindexed UNCOMPRESSED
PLAIN V1 data pages. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer

open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Repeated.Writer
open ListPath.Writer (ValueEncoding signedValues)
open Tree.Writer (checked require)
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows (Payload)

@[expose] public section

abbrev Limits := Tree.Writer.Limits
abbrev Error := Tree.Writer.Error Rows.Error
abbrev Output := Tree.Writer.Output
abbrev WrittenGroup := Tree.Writer.WrittenGroup Kind Payload

structure Input where
  schema : Arrow.RecursiveSchema.Schema LogicalKind
  groups : List Observation
  checksum : Bool := false

def booleanValues (values : List Payload) : List Bool :=
  values.filterMap fun
    | .boolean value => some value
    | .signed _ => none

def signedWords (values : List Payload) : List RecursiveSchema.Chunk.Word :=
  values.filterMap fun
    | .signed word => some word
    | .boolean _ => none

def acceptsSigned (kind : RecursiveSchema.Kind) : Payload → Bool
  | .signed (.int32 _) => kind == .int32
  | .signed (.int64 _) => kind == .int64
  | .boolean _ => false

def values : Kind → ValueEncoding Payload
  | .boolean =>
    ⟨fun values => .ok (Plain.booleanByteCount values.length), fun | .boolean _ => true | .signed _ => false,
      Plain.encodeBoolean ∘ booleanValues⟩
  | .signed kind =>
    let signed := signedValues kind
    ⟨fun values => signed.measure (signedWords values), acceptsSigned kind, signed.encode ∘ signedWords⟩

def repetitions (leaf : LeafPlan Kind) : Nat :=
  match leaf.path.kind with
  | .boolean => (booleanPlan leaf).maxRepetition
  | .signed kind => (signedPlan leaf kind).path.shape.repetitions

def definitions (leaf : LeafPlan Kind) : Nat :=
  match leaf.path.kind with
  | .boolean => (booleanPlan leaf).maxDefinition
  | .signed kind => (signedPlan leaf kind).path.shape.definitions

def encoding : Tree.Writer.Encoding Kind Payload :=
  ⟨Rows.cells, repetitions, definitions, values⟩

abbrev Construction (limits : Limits) (input : Input) :=
  Tree.Writer.ConstructionFor encoding Rows.Events.leafKind limits input.schema input.groups input.checksum

abbrev Built (limits : Limits) (input : Input) :=
  Tree.Writer.BuiltFor encoding Rows.Events.leafKind limits input.schema input.groups input.checksum

def build (limits : Limits) (input : Input) : Except Error (Built limits input) :=
  Tree.Writer.buildFor encoding Rows.Events.leafKind limits input.schema input.groups input.checksum

def originalTraces {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled schemaLimits snapshot} {caps : Tree.Rows.Limits} {ordinal : Nat}
    (result : Rows.Checked compiled caps ordinal) : Tree.Rows.Projection.Traces Payload :=
  (result.input.leaves.map fun leaf => Rows.originalAtoms leaf.bound.carrier leaf.observation).toArray

abbrev GroupReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  Tree.Writer.GroupReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader)
    Rows.Checked.observation originalTraces

abbrev GroupsReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  Tree.Writer.GroupsReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader)
    Rows.Checked.observation originalTraces

structure Readback (limits : Limits) (input : Input) (output : Output) (groups : List WrittenGroup) : Prop where
  original : ∃ source,
    Mixed.openFile limits.schema.snapshot output.bytes = .ok source ∧ source.snapshot.bytes = output.bytes ∧
    Tree.Writer.declaration Rows.Events.leafKind source.schema = input.schema ∧
    source.snapshot.footer = output.footer ∧ source.snapshot.metadata = output.metadata ∧
    source.snapshot.groupCount = input.groups.length ∧ GroupsReadback limits source.schema 0 input.groups groups

structure Checked (limits : Limits) (input : Input) where
  built : Built limits input
  readback : Readback limits input built.output built.groups

end

/-- The original mixed reader checks the file and every group against the
input's exact typed observations and original ordered slots. -/
public def certify (limits : Limits) (input : Input) (built : Built limits input) :
    Except Error (PLift (Readback limits input built.output built.groups)) := do
  let ⟨source, opened⟩ ← checked (Mixed.openFile limits.schema.snapshot built.output.bytes) .openReadback
  let ⟨same⟩ ← require (Schema.equalFor limits.schema.snapshot.maxSchemaDepth
    (Tree.Writer.declaration Rows.Events.leafKind source.schema) input.schema = true) .readbackMismatch
  let ⟨original⟩ ← require (source.snapshot.footer = built.output.footer ∧
    source.snapshot.metadata = built.output.metadata ∧ source.snapshot.groupCount = input.groups.length)
    .readbackMismatch
  let ⟨groups⟩ ← Tree.Writer.readGroupsFor limits.schema.snapshot.maxSchemaDepth
    (Rows.readGroupChecked source.schema limits.reader) Rows.Checked.observation originalTraces 0 input.groups built.groups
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

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer
