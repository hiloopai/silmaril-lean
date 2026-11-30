module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Writer.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.Writer.Schema.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Thms
import Silmaril.Formats.Parquet.Snapshot.Thms

/-! A checked, schema-driven signed Tree writer using the native V1
payload and Compact footer assemblers. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer

open Arrow.RecursiveSchema (FieldKind)
open Arrow.RecursiveSchema.Batch.Rows (Observation)
open Repeated.Writer
open ListPath.Writer (frameSize)
open RecursiveSchema.ListPath.Rows (Atom)
open RecursiveSchema.Chunk (Word)
open Occurrences (Cells signedCells)

@[expose] public section

abbrev Input := ListPath.Writer.Input
abbrev Output := ListPath.Writer.Output

structure Limits extends ListPath.Writer.Limits where
  maxColumns : Nat := 1024
  maxGroupSlots : Nat := 8 * 1024 * 1024

def Limits.reader (limits : Limits) : Rows.Limits :=
  ⟨limits.chunk, limits.maxColumns, limits.maxGroupSlots⟩

inductive Error (ReadError : Type := Rows.Error) where
  | schema (cause : Schema.Error)
  | groupLimit (actual : Nat)
  | totalRowLimit (actual : Nat)
  | columnLimit (actual : Nat)
  | rowCount (group declared actual : Nat)
  | rowLimit (group actual : Nat)
  | projection (group : Nat)
  | slotLimit (group column actual : Nat)
  | groupSlotLimit (group actual : Nat)
  | totalSlotLimit (group actual : Nat)
  | page (group column : Nat) (cause : ListPath.Writer.Error)
  | openReadback (cause : Repeated.Error)
  | readback (group : Nat) (cause : ReadError)
  | readbackMismatch
  deriving DecidableEq, Repr

/-- The projection and PLAIN values for a family of typed Tree leaves. -/
structure Encoding (K Payload : Type) (Value : Type := Arrow.RecursiveSchema.Batch.Rows.Value) where
  cells : Cells K Payload Value
  repetitions : LeafPlan K → Nat
  definitions : LeafPlan K → Nat
  values : K → ListPath.Writer.ValueEncoding Payload

def signedEncoding : Encoding Kind Word :=
  ⟨signedCells, fun leaf => leaf.path.shape.repetitions, fun leaf => leaf.path.shape.definitions,
    ListPath.Writer.signedValues⟩

structure WrittenColumn (K : Type := Kind) where
  index : Schema.ColumnIndex K
  page : PlainV1Writer.Encoded

structure ColumnWireFor {K Payload Value : Type} (encoding : Encoding K Payload Value) (limits : Limits)
    (checksum : Bool) (leaf : LeafPlan K) (offset : Nat) (atoms : List (Atom Payload))
    (column : WrittenColumn K) : Prop where
  frame : ListPath.Writer.FrameWireFor limits.toLimits checksum offset atoms.length
    (ListPath.Writer.bodyFor (encoding.repetitions leaf) (encoding.definitions leaf)
      (encoding.values leaf.path.kind) atoms) column.page
  index : column.index = ⟨leaf.path.kind, leaf.path.site.location.path, atoms.length, offset, frameSize column.page⟩
  pageCap : 1 ≤ limits.chunk.framing.maxPages
  slotCap : atoms.length ≤ ListPath.Writer.slotBudget limits.toLimits
  levelCap : ListPath.Writer.LevelsFitFor limits.toLimits
    (encoding.repetitions leaf) (encoding.definitions leaf) atoms.length
  valuesFit : atoms.all (fun atom => (atom.word.map (encoding.values leaf.path.kind).accepts).getD true) = true
  valueMeasure : ∃ size, (encoding.values leaf.path.kind).measure (atoms.filterMap (·.word)) = .ok size

abbrev ColumnWire := ColumnWireFor signedEncoding

inductive ColumnsWireFor {K Payload Value : Type} (encoding : Encoding K Payload Value) (limits : Limits) (checksum : Bool) :
    Nat → List (LeafPlan K) → List (List (Atom Payload)) → List (WrittenColumn K) → Prop where
  | nil (offset : Nat) : ColumnsWireFor encoding limits checksum offset [] [] []
  | cons {offset leaf leaves atoms traces first rest} :
      ColumnWireFor encoding limits checksum leaf offset atoms first →
      ColumnsWireFor encoding limits checksum (offset + frameSize first.page) leaves traces rest →
      ColumnsWireFor encoding limits checksum offset (leaf :: leaves) (atoms :: traces) (first :: rest)

abbrev ColumnsWire := ColumnsWireFor signedEncoding

structure WrittenGroup (K : Type := Kind) (Payload : Type := Word) where
  index : Schema.GroupIndex K
  columns : List (WrittenColumn K)
  traces : Rows.Projection.Traces Payload
  slots : Nat

def WrittenGroup.size {K Payload : Type} (group : WrittenGroup K Payload) : Nat :=
  group.columns.foldl (fun bytes column => bytes + frameSize column.page) 0

structure GroupWireFor {K Payload Value : Type} [Repeated.LeafKind K]
    {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (encoding : Encoding K Payload Value) (limits : Limits) (checksum : Bool)
    (compiled : Compiled schemaLimits snapshot K) (offset priorSlots : Nat)
    (input : Observation Value) (output : WrittenGroup K Payload) : Prop where
  counts : Rows.Projection.countsFor encoding.cells
    (Occurrences.widths compiled.declarations.length compiled.leaves)
    compiled.leaves.size schemaLimits.maxSchemaDepth compiled.schema.fields input.rows =
      some (output.traces.map List.length)
  projected : Rows.Projection.traceFor encoding.cells
    (Occurrences.widths compiled.declarations.length compiled.leaves)
    compiled.leaves.size schemaLimits.maxSchemaDepth compiled.schema.fields input.rows = some output.traces
  encoded : ColumnsWireFor encoding limits checksum offset compiled.leaves.toList output.traces.toList output.columns
  index : output.index = ⟨input.rowCount, output.columns.map WrittenColumn.index⟩
  rowCount : input.rowCount = input.rows.length
  rowCap : input.rowCount ≤ limits.chunk.maxRows
  slots : output.slots = (output.traces.map List.length).toList.sum
  slotCap : output.slots ≤ limits.maxGroupSlots
  fileSlotCap : priorSlots + output.slots ≤ limits.maxTotalSlots

abbrev GroupWire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} :=
  GroupWireFor (schemaLimits := schemaLimits) (snapshot := snapshot) signedEncoding

inductive GroupsWireFor {K Payload Value : Type} [Repeated.LeafKind K]
    {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (encoding : Encoding K Payload Value) (limits : Limits) (checksum : Bool)
    (compiled : Compiled schemaLimits snapshot K) :
    Nat → Nat → List (Observation Value) → List (WrittenGroup K Payload) → Prop where
  | nil (offset priorSlots : Nat) : GroupsWireFor encoding limits checksum compiled offset priorSlots [] []
  | cons {offset priorSlots input inputs group groups} :
      GroupWireFor encoding limits checksum compiled offset priorSlots input group →
      GroupsWireFor encoding limits checksum compiled (offset + group.size) (priorSlots + group.slots) inputs groups →
      GroupsWireFor encoding limits checksum compiled offset priorSlots (input :: inputs) (group :: groups)

abbrev GroupsWire {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} :=
  GroupsWireFor (schemaLimits := schemaLimits) (snapshot := snapshot) signedEncoding

def payload {K Payload : Type} (groups : List (WrittenGroup K Payload)) : Bytes :=
  groups.foldl (fun bytes group =>
    group.columns.foldl (fun bytes column => (bytes.append column.page.headerBytes).append column.page.body) bytes)
    .empty

def declaration {K A : Type} [Repeated.LeafKind K] [FieldKind A]
    {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (leafKind : K → A) (compiled : Compiled schemaLimits snapshot K) : Arrow.RecursiveSchema.Schema A :=
  ⟨compiled.schema.fields.map (Repeated.Field.arrowFor leafKind)⟩

structure ConstructionFor {K Payload A Value : Type} [Repeated.LeafKind K] [FieldKind A] [Schema.PlanKind A]
    (encoding : Encoding K Payload Value) (leafKind : K → A) (limits : Limits)
    (schema : Arrow.RecursiveSchema.Schema A) (inputs : List (Observation Value)) (checksum : Bool)
    (output : Output) (groups : List (WrittenGroup K Payload)) : Prop where
  groupCap : inputs.length ≤ ListPath.Writer.groupBudget limits.toLimits
  rowCap : (inputs.map (·.rowCount)).sum < 2^63 ∧ (inputs.map (·.rowCount)).sum ≤ limits.maxTotalRows
  original : ∃ declared schemaOnly source,
    Schema.planForKind limits.schema true schema = .ok declared ∧
    Schema.wrapFor (K := K) limits.schema .empty declared [] = .ok schemaOnly ∧
    Tree.openFileFor K limits.schema.snapshot schemaOnly.bytes = .ok source ∧
    declaration leafKind source.schema = schema ∧ source.schema.leaves.size ≤ limits.maxColumns ∧
    GroupsWireFor encoding limits checksum source.schema 4 0 inputs groups ∧
    let indices := groups.map WrittenGroup.index
    Schema.wrapFor limits.schema (payload groups) declared indices = .ok ⟨output.bytes, output.footer⟩ ∧
    output.metadata = Schema.metadataFor declared indices

abbrev Construction (limits : Limits) (input : Input) :=
  ConstructionFor signedEncoding Kind.arrow limits input.schema input.groups input.checksum

structure BuiltFor {K Payload A Value : Type} [Repeated.LeafKind K] [FieldKind A] [Schema.PlanKind A]
    (encoding : Encoding K Payload Value) (leafKind : K → A) (limits : Limits)
    (schema : Arrow.RecursiveSchema.Schema A) (inputs : List (Observation Value)) (checksum : Bool) where
  output : Output
  groups : List (WrittenGroup K Payload)
  construction : ConstructionFor encoding leafKind limits schema inputs checksum output groups

structure Built (limits : Limits) (input : Input) where
  output : Output
  groups : List WrittenGroup
  construction : Construction limits input output groups

def GroupReadbackFor {K Payload E Value : Type} {R : Nat → Type} (read : (ordinal : Nat) → Except E (R ordinal)) (observe : {ordinal : Nat} → R ordinal → Observation Value)
    (traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload) (ordinal : Nat) (input : Observation Value)
    (written : WrittenGroup K Payload) : Prop :=
  ∃ result, read ordinal = .ok result ∧ observe result = input ∧ traces result = written.traces

inductive GroupsReadbackFor {K Payload E Value : Type} {R : Nat → Type}
    (read : (ordinal : Nat) → Except E (R ordinal)) (observe : {ordinal : Nat} → R ordinal → Observation Value) (traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload) :
    Nat → List (Observation Value) → List (WrittenGroup K Payload) → Prop where
  | nil (ordinal : Nat) : GroupsReadbackFor read observe traces ordinal [] []
  | cons {ordinal input inputs group groups} :
      GroupReadbackFor read observe traces ordinal input group →
      GroupsReadbackFor read observe traces (ordinal + 1) inputs groups →
      GroupsReadbackFor read observe traces ordinal (input :: inputs) (group :: groups)

def GroupReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  GroupReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader) Rows.GroupResult.observation
    (fun result => (Rows.tapes result.inputs).map Occurrences.Tape.atoms)

abbrev GroupsReadback {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (compiled : Compiled schemaLimits snapshot) :=
  GroupsReadbackFor (K := Kind) (Rows.readGroupChecked compiled limits.reader) Rows.GroupResult.observation
    (fun result => (Rows.tapes result.inputs).map Occurrences.Tape.atoms)

structure Readback (limits : Limits) (input : Input) (output : Output) (groups : List WrittenGroup) : Prop where
  original : ∃ source,
    Tree.openFile limits.schema.snapshot output.bytes = .ok source ∧ source.snapshot.bytes = output.bytes ∧
    source.schema.arrow = input.schema ∧ source.snapshot.footer = output.footer ∧
    source.snapshot.metadata = output.metadata ∧ source.snapshot.groupCount = input.groups.length ∧
    GroupsReadback limits source.schema 0 input.groups groups

structure Checked (limits : Limits) (input : Input) extends Built limits input where
  readback : Readback limits input output groups

end

public def require {E : Type} (condition : Prop) [Decidable condition] (error : Error E) : Except (Error E) (PLift condition) :=
  if valid : condition then .ok ⟨valid⟩ else .error error

public def checked {α ε E : Type} (result : Except ε α) (report : ε → Error E) :
    Except (Error E) {value // result = .ok value} :=
  match result with
  | .ok value => .ok ⟨value, rfl⟩
  | .error cause => .error (report cause)

private def writeColumn {K Payload E Value : Type} (encoding : Encoding K Payload Value) (limits : Limits) (checksum : Bool)
    (group offset : Nat) (leaf : LeafPlan K) (atoms : List (Atom Payload)) :
    Except (Error E) {column // ColumnWireFor encoding limits checksum leaf offset atoms column} := do
  let fail := Error.page (ReadError := E) group leaf.column
  let slotCount := atoms.length
  let ⟨pageCap⟩ ← require (1 ≤ limits.chunk.framing.maxPages) (fail (.pageLimit group))
  let ⟨slotCap⟩ ← require (slotCount ≤ ListPath.Writer.slotBudget limits.toLimits)
    (.slotLimit group leaf.column slotCount)
  let repetitions := encoding.repetitions leaf
  let definitions := encoding.definitions leaf
  let ⟨levelCap⟩ ← (ListPath.Writer.checkLevelsFor limits.toLimits repetitions definitions group slotCount).mapError fail
  let ⟨page, wire, valuesFit, measure⟩ ← (ListPath.Writer.writeFrameFor limits.toLimits checksum repetitions definitions
    (encoding.values leaf.path.kind) group offset atoms).mapError fail
  return ⟨⟨⟨leaf.path.kind, leaf.path.site.location.path, slotCount, offset, frameSize page⟩, page⟩,
    ⟨wire, rfl, pageCap, slotCap, levelCap, valuesFit, measure⟩⟩

private def writeColumns {K Payload E Value : Type} (encoding : Encoding K Payload Value) (limits : Limits) (checksum : Bool) (group : Nat) :
    (offset : Nat) → (leaves : List (LeafPlan K)) → (traces : List (List (Atom Payload))) →
      Except (Error E) {columns // ColumnsWireFor encoding limits checksum offset leaves traces columns}
  | offset, [], [] => .ok ⟨[], .nil offset⟩
  | offset, leaf :: leaves, atoms :: traces => do
    let ⟨first, wire⟩ ← writeColumn encoding limits checksum group offset leaf atoms
    let ⟨rest, tail⟩ ← writeColumns encoding limits checksum group (offset + frameSize first.page) leaves traces
    return ⟨first :: rest, .cons wire tail⟩
  | _, _, _ => .error (.projection group)

private def writeGroup {K Payload E Value : Type} [Repeated.LeafKind K]
    (encoding : Encoding K Payload Value) {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (checksum : Bool) (compiled : Compiled schemaLimits snapshot K)
    (ordinal offset priorSlots : Nat) (input : Observation Value) :
    Except (Error E) {group // GroupWireFor encoding limits checksum compiled offset priorSlots input group} := do
  let ⟨rowCount⟩ ← require (input.rowCount = input.rows.length)
    (.rowCount ordinal input.rowCount input.rows.length)
  let ⟨rowCap⟩ ← require (input.rowCount ≤ limits.chunk.maxRows) (.rowLimit ordinal input.rowCount)
  let widths := Occurrences.widths compiled.declarations.length compiled.leaves
  let count := compiled.leaves.size
  let depth := schemaLimits.maxSchemaDepth
  let fields := compiled.schema.fields
  match counted : Rows.Projection.countsFor encoding.cells widths count depth fields input.rows with
  | none => throw (.projection ordinal)
  | some slotCounts =>
    for (slots, column) in slotCounts.toList.zipIdx do
      if slots > ListPath.Writer.slotBudget limits.toLimits then throw (.slotLimit ordinal column slots)
    let slots := slotCounts.toList.sum
    let ⟨groupCap⟩ ← require (slots ≤ limits.maxGroupSlots) (.groupSlotLimit ordinal slots)
    let ⟨fileCap⟩ ← require (priorSlots + slots ≤ limits.maxTotalSlots) (.totalSlotLimit ordinal (priorSlots + slots))
    match projected : Rows.Projection.traceFor encoding.cells widths count depth fields input.rows with
    | none => throw (.projection ordinal)
    | some traces =>
      let ⟨exactCounts⟩ ← require (slotCounts = traces.map List.length) (.projection ordinal)
      let ⟨columns, encoded⟩ ← writeColumns encoding limits checksum ordinal offset compiled.leaves.toList traces.toList
      return ⟨⟨⟨input.rowCount, columns.map WrittenColumn.index⟩, columns, traces, slots⟩,
        ⟨counted.trans (congrArg some exactCounts), projected, encoded, rfl, rowCount, rowCap,
          congrArg (fun counts => counts.toList.sum) exactCounts, groupCap, fileCap⟩⟩

public def packFor {K Payload E Value : Type} [Repeated.LeafKind K]
    (encoding : Encoding K Payload Value) {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    (limits : Limits) (checksum : Bool) (compiled : Compiled schemaLimits snapshot K)
    (inputs : List (Observation Value)) (ordinal offset priorSlots : Nat) :
    Except (Error E) {groups // GroupsWireFor encoding limits checksum compiled offset priorSlots inputs groups} :=
  go inputs ordinal offset priorSlots [] (fun wire => wire)
where
  go : (pending : List (Observation Value)) → (atGroup atByte usedSlots : Nat) →
    (reversed : List (WrittenGroup K Payload)) →
    (∀ {tail}, GroupsWireFor encoding limits checksum compiled atByte usedSlots pending tail →
      GroupsWireFor encoding limits checksum compiled offset priorSlots inputs (reversed.reverse ++ tail)) →
    Except (Error E) {groups // GroupsWireFor encoding limits checksum compiled offset priorSlots inputs groups}
    | [], _, atByte, usedSlots, reversed, finish =>
      .ok ⟨reversed.reverse, by simpa using finish (.nil atByte usedSlots)⟩
    | input :: pending, atGroup, atByte, usedSlots, reversed, finish => do
      let ⟨group, wire⟩ ← writeGroup encoding limits checksum compiled atGroup atByte usedSlots input
      go pending (atGroup + 1) (atByte + group.size) (usedSlots + group.slots) (group :: reversed)
        (fun tail => by simpa [List.reverse_cons, List.append_assoc] using finish (.cons wire tail))


public def checkFile {E Value : Type} (limits : Limits) (groups : List (Observation Value)) :
    Except (Error E) (PLift (groups.length ≤ ListPath.Writer.groupBudget limits.toLimits ∧
      (groups.map (·.rowCount)).sum < 2^63 ∧ (groups.map (·.rowCount)).sum ≤ limits.maxTotalRows)) := do
  let ⟨groupCap⟩ ← require (groups.length ≤ ListPath.Writer.groupBudget limits.toLimits)
    (.groupLimit groups.length)
  let totalRows := (groups.map (·.rowCount)).sum
  let ⟨rowCap⟩ ← require (totalRows < 2^63 ∧ totalRows ≤ limits.maxTotalRows) (.totalRowLimit totalRows)
  return ⟨groupCap, rowCap⟩

/-- Compile the emitted schema-only footer and use its ordered leaf plan
to build each physical column and the final file envelope. -/
public def buildFor {K Payload A E Value : Type} [Repeated.LeafKind K] [FieldKind A] [Schema.PlanKind A] [DecidableEq A]
    (encoding : Encoding K Payload Value) (leafKind : K → A) (limits : Limits)
    (schema : Arrow.RecursiveSchema.Schema A) (inputs : List (Observation Value)) (checksum : Bool) :
    Except (Error E) (BuiltFor encoding leafKind limits schema inputs checksum) := do
  let ⟨groupCap, rowCap⟩ ← checkFile limits inputs
  let ⟨declared, planned⟩ ← checked (Schema.planForKind limits.schema true schema) .schema
  let ⟨schemaOnly, wrapped⟩ ← checked (Schema.wrapFor (K := K) limits.schema .empty declared []) .schema
  let ⟨source, opened⟩ ← checked (Tree.openFileFor K limits.schema.snapshot schemaOnly.bytes) .openReadback
  let ⟨same⟩ ← require (Schema.equalFor limits.schema.snapshot.maxSchemaDepth
    (declaration leafKind source.schema) schema = true) .readbackMismatch
  let ⟨columnsCap⟩ ← require (source.schema.leaves.size ≤ limits.maxColumns) (.columnLimit source.schema.leaves.size)
  let ⟨groups, packed⟩ ← packFor encoding limits checksum source.schema inputs 0 4 0
  let indices := groups.map WrittenGroup.index
  let ⟨file, original⟩ ← checked (Schema.wrapFor limits.schema (payload groups) declared indices) .schema
  return ⟨⟨file.bytes, file.footer, Schema.metadataFor declared indices⟩, groups,
    ⟨groupCap, rowCap, declared, schemaOnly, source, planned, wrapped, opened,
      Schema.equalFor_exact same, columnsCap, packed, original, rfl⟩⟩

public def build (limits : Limits) (input : Input) : Except Error (Built limits input) := do
  let built ← buildFor signedEncoding Kind.arrow limits input.schema input.groups input.checksum
  return ⟨built.output, built.groups, built.construction⟩

public def readGroupsUsing {K Payload E Value : Type} {R : Nat → Type} [DecidableEq Payload]
    (check : (actual expected : Observation Value) → Except (Error E) (PLift (actual = expected)))
    (read : (ordinal : Nat) → Except E (R ordinal))
    (observe : {ordinal : Nat} → R ordinal → Observation Value)
    (traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload)
    (ordinal : Nat) (inputs : List (Observation Value)) (groups : List (WrittenGroup K Payload)) :
    Except (Error E) (PLift (GroupsReadbackFor read observe traces ordinal inputs groups)) :=
  go ordinal inputs groups id
where
  go : (atGroup : Nat) → (pending : List (Observation Value)) → (rest : List (WrittenGroup K Payload)) →
    (GroupsReadbackFor read observe traces atGroup pending rest →
      GroupsReadbackFor read observe traces ordinal inputs groups) →
    Except (Error E) (PLift (GroupsReadbackFor read observe traces ordinal inputs groups))
    | atGroup, [], [], finish => .ok ⟨finish (.nil atGroup)⟩
    | atGroup, input :: pending, group :: rest, finish => do
      let ⟨result, accepted⟩ ← checked (read atGroup) (.readback atGroup)
      let ⟨same⟩ ← check (observe result) input
      let ⟨slots⟩ ← require (traces result = group.traces) .readbackMismatch
      go (atGroup + 1) pending rest (fun tail => finish (.cons ⟨result, accepted, same, slots⟩ tail))
    | _, _, _, _ => .error .readbackMismatch

public def readGroupsFor {K Payload E : Type} {R : Nat → Type} [DecidableEq Payload] (depth : Nat)
    (read : (ordinal : Nat) → Except E (R ordinal)) (observe : {ordinal : Nat} → R ordinal → Observation)
    (traces : {ordinal : Nat} → R ordinal → Rows.Projection.Traces Payload) :=
  readGroupsUsing (K := K) (fun actual expected => do
    let ⟨same⟩ ← require (Arrow.RecursiveSchema.Batch.Writer.agrees depth actual expected = true) .readbackMismatch
    return ⟨Arrow.RecursiveSchema.Batch.Writer.agrees_exact same⟩) read observe traces

/-- Accept the emitted file only after the original Tree reader checks
every group and its complete ordered signed traces. -/
public def certify (limits : Limits) (input : Input) (built : Built limits input) :
    Except Error (PLift (Readback limits input built.output built.groups)) := do
  let ⟨source, opened⟩ ← checked (Tree.openFile limits.schema.snapshot built.output.bytes) .openReadback
  let ⟨same⟩ ← require (Schema.equal limits.schema.snapshot.maxSchemaDepth source.schema.arrow input.schema = true)
    .readbackMismatch
  let ⟨original⟩ ← require (source.snapshot.footer = built.output.footer ∧
    source.snapshot.metadata = built.output.metadata ∧ source.snapshot.groupCount = input.groups.length)
    .readbackMismatch
  let ⟨groups⟩ ← readGroupsFor limits.schema.snapshot.maxSchemaDepth
    (Rows.readGroupChecked source.schema limits.reader) Rows.GroupResult.observation
    (fun result => (Rows.tapes result.inputs).map Occurrences.Tape.atoms) 0 input.groups built.groups
  have bytes := (Snapshot.checkRecursive_exact source.original).2.1
  return ⟨source, opened, bytes, Schema.equal_exact same, original.1, original.2.1, original.2.2, groups⟩

@[expose] public section

def emitChecked (limits : Limits) (input : Input) : Except Error (Checked limits input) := do
  let built ← build limits input
  let ⟨readback⟩ ← certify limits input built
  return ⟨built, readback⟩

def emit (limits : Limits) (input : Input) : Except Error Output :=
  (emitChecked limits input).map (·.output)

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer
