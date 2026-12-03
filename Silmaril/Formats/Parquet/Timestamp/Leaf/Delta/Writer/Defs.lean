module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Defs
public import Silmaril.Formats.Parquet.Timestamp.FromIpc.Defs
public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer.Defs

/-! One flat modern TIMESTAMP leaf, one nonempty group and one uncompressed
DELTA_BINARY_PACKED DataPage V1. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer

open FlatInt32Writer

structure Input where
  name : String
  descriptor : Timestamp.Descriptor
  nullable : Bool
  slots : List (Option Int64)

structure Limits where
  snapshot : Snapshot.Limits := {}
  leaf : Leaf.Limits := {}
  packed : DeltaBinaryPacked.Limits := Delta.defaultLimits
  maxFileBytes : Nat := 32 * 1024 * 1024

inductive Error where
  | schemaLimit
  | emptyGroup
  | rowLimit
  | requiredNull
  | levelBytes
  | pageBytes
  | headerLimit
  | fileLimit
  | scalar (cause : DeltaBinaryPacked.Writer.Error)
  | footer (cause : Compact.Error)
  | extent
  | readback (cause : Leaf.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

structure Plan where
  rows : Nat
  scalar : DeltaBinaryPacked.Writer.Internal.Measured
  levelSectionBytes : Nat
  header : Bytes
  footer : Bytes

def Plan.bodySize (plan : Plan) : Nat := plan.levelSectionBytes + plan.scalar.bytes

def Plan.frame (plan : Plan) : Parquet.Page.Frame :=
  let start := 4 + plan.header.length
  ⟨⟨plan.bodySize, plan.bodySize, none, .dataV1 ⟨plan.rows, 5, 3, 3⟩⟩,
    ⟨4, start⟩, ⟨start, start + plan.bodySize⟩⟩

def Plan.footerSpan (plan : Plan) : Footer.Span :=
  let start := plan.frame.payload.stop
  ⟨start, start + plan.footer.length⟩

/-- The fixed uncompressed DataPage V1 header with delta values and RLE levels. -/
def header (rows body cap : Nat) : Except Compact.Error Bytes :=
  let write : Compact.Write Unit := do
    Compact.field 1 5
    Compact.integer .i32 0
    for value in [body, body] do
      Compact.field 1 5
      Compact.integer .i32 value
    Compact.field 2 12
    for value in [Int.ofNat rows, 5, 3, 3] do
      Compact.field 1 5
      Compact.integer .i32 value
    Compact.octet 0
    Compact.octet 0
  (write.run ⟨cap, .empty⟩).map (·.2.bytes)

/-- One flat uncompressed INT64 column chunk with delta values and RLE levels. -/
def chunk (rows : Nat) (index : Compact.ColumnIndex) : Compact.Write Unit := do
  Compact.field 2 6
  Compact.integer .i64 0
  Compact.field 1 12
  Compact.field 1 5
  Compact.integer .i32 2
  Compact.field 1 9
  Compact.listHeader 5 2
  Compact.integer .i32 5
  Compact.integer .i32 3
  Compact.field 1 9
  Compact.listHeader 8 1
  Compact.text index.name
  Compact.field 1 5
  Compact.integer .i32 0
  for value in [rows, index.size, index.size] do
    Compact.field 1 6
    Compact.integer .i64 value
  Compact.field 2 6
  Compact.integer .i64 index.span.start
  Compact.octet 0
  Compact.octet 0

structure PagePlan where
  rows : Nat
  scalar : DeltaBinaryPacked.Writer.Internal.Measured
  levelSectionBytes : Nat
  header : Bytes

def PagePlan.bodySize (page : PagePlan) : Nat := page.levelSectionBytes + page.scalar.bytes

def PagePlan.size (page : PagePlan) : Nat := page.header.length + page.bodySize

/-- Plan exactly one independent delta stream and its V1 level and header lengths. -/
def planPage (limits : Limits) (input : Input) : Except Error PagePlan := do
  let rowCap := min (min limits.leaf.maxRows limits.leaf.page.levels.values) (Hybrid.runLimit - 1)
  let rows := (input.slots.take (rowCap + 1)).length
  if rowCap < rows then throw .rowLimit
  if rows = 0 then throw .emptyGroup
  if !input.nullable && input.slots.any Option.isNone then throw .requiredNull
  let defs := if input.nullable then 2 * rows else 0
  if defs > limits.leaf.page.levels.bytes then throw .levelBytes
  let levelSectionBytes := if input.nullable then 4 + defs else 0
  let bodyCap := min (min limits.leaf.page.compressedBytes limits.leaf.page.uncompressedBytes) (2 ^ 31 - 1)
  if bodyCap < levelSectionBytes then throw .pageBytes
  let fileCap := min limits.maxFileBytes (2 ^ 63 - 1)
  if fileCap < 12 + levelSectionBytes then throw .fileLimit
  let scalar ← (DeltaBinaryPacked.Writer.Internal.plan limits.packed (input.slots.filterMap id)).mapError .scalar
  let body := levelSectionBytes + scalar.bytes
  if bodyCap < body then throw .pageBytes
  if limits.leaf.framing.maxPages = 0 then throw .headerLimit
  let pageHeader ← (header rows body limits.leaf.framing.maxHeaderBytes).mapError (fun _ => .headerLimit)
  return ⟨rows, scalar, levelSectionBytes, pageHeader⟩

/-- Plan scalar, level, header and footer lengths before materializing the page. -/
def plan (limits : Limits) (input : Input) : Except Error Plan := do
  let footer := limits.snapshot.footer
  if footer.compact.maxCollectionSize < 2 ||
      max 6 input.name.utf8ByteSize > footer.compact.maxBinaryBytes then throw .schemaLimit
  let page ← planPage limits input
  let fileCap := min limits.maxFileBytes (2 ^ 63 - 1)
  let stop := 4 + page.size
  if fileCap < stop + 8 then throw .fileLimit
  let footerCap := min (min footer.maxFooterBytes (2 ^ 32 - 1)) (fileCap - stop - 8)
  let index : Compact.ColumnIndex := ⟨input.name, input.nullable, ⟨4, stop⟩⟩
  let footer ← (Compact.encodeGroupsWith footerCap [FromIpc.Internal.leaf input.descriptor index]
    (Compact.groupWith chunk Compact.ColumnIndex.size) [(page.rows, [index])]).mapError .footer
  return ⟨page.rows, page.scalar, page.levelSectionBytes, page.header, footer⟩

def levelSection (input : Input) : Bytes :=
  if input.nullable then
    let defs := PlainV1Writer.definitionOctets input.slots
    Bytes.ofList (KBytes.unpack 4 defs.length ++ defs)
  else .empty

def assemble (input : Input) (plan : Plan) : Except Error Bytes := do
  let levels := levelSection input
  let values := plan.scalar.wire
  if levels.length ≠ plan.levelSectionBytes || values.length ≠ plan.scalar.bytes then throw .extent
  let data := ((Footer.magic.append plan.header).append levels).append values
  let trailer := (Bytes.ofList (KBytes.unpack 4 plan.footer.length)).append Footer.magic
  return (data.append plan.footer).append trailer

/-- Metadata and physical bounds are checked against the same emitted snapshot. -/
def Matches (limits : Limits) (input : Input) (wire : Bytes) (plan : Plan)
    (bound : Leaf.Bound) (group : Delta.CheckedGroup) : Prop :=
  wire.length ≤ limits.maxFileBytes ∧ bound.snapshot.bytes = wire ∧
  bound.snapshot.metadata.schema.length = 2 ∧ bound.snapshot.groupCount = 1 ∧
  bound.binding.leaf.name = input.name ∧
  bound.binding.leaf.repetition = some (if input.nullable then .optional else .required) ∧
  bound.binding.descriptor.unit = input.descriptor.unit ∧
  bound.binding.descriptor.isAdjustedToUTC = input.descriptor.isAdjustedToUTC ∧
  bound.snapshot.metadata.numRows = Int.ofNat input.slots.length ∧
  group.chunk.group.numRows = Int.ofNat input.slots.length ∧
  group.chunk.group.columns.length = 1 ∧
  group.chunk.column.metadata.codec = 0 ∧ group.chunk.column.metadata.encodings = [5, 3] ∧
  plan.rows = input.slots.length ∧ group.frames = [plan.frame] ∧
  group.chunk.span = ⟨4, plan.frame.payload.stop⟩ ∧
  bound.snapshot.footer = plan.footerSpan ∧ plan.footerSpan.stop + 8 = wire.length

instance (limits : Limits) (input : Input) (wire : Bytes) (plan : Plan)
    (bound : Leaf.Bound) (group : Delta.CheckedGroup) :
    Decidable (Matches limits input wire plan bound group) := by
  unfold Matches
  infer_instance

end Internal

/-- Successful output is one exact checked file, including its original page and footer. -/
def FileWire (limits : Limits) (input : Input) (wire : Bytes) : Prop :=
  ∃ (plan : Internal.Plan) (bound : Leaf.Bound) (group : Delta.CheckedGroup),
    Internal.plan limits input = .ok plan ∧ Internal.assemble input plan = .ok wire ∧
    Leaf.openLeaf limits.snapshot wire 1 = .ok bound ∧
    Delta.checkGroup limits.leaf bound 0 = .ok group ∧
    Internal.Matches limits input wire plan bound group ∧
    Delta.decodePage limits.packed limits.leaf.page bound 0 plan.frame 0 = .ok input.slots

namespace Internal

def emitChecked (limits : Limits) (input : Input) :
    Except Error { wire : Bytes // FileWire limits input wire } := do
  match planned : plan limits input with
  | .error cause => throw cause
  | .ok plannedFile =>
    match assembled : assemble input plannedFile with
    | .error cause => throw cause
    | .ok wire =>
      match opened : Leaf.openLeaf limits.snapshot wire 1 with
      | .error cause => throw (.readback cause)
      | .ok bound =>
        match checked : Delta.checkGroup limits.leaf bound 0 with
        | .error cause => throw (.readback cause)
        | .ok group =>
          if agrees : Matches limits input wire plannedFile bound group then
            match decoded : Delta.decodePage limits.packed limits.leaf.page bound 0 plannedFile.frame 0 with
            | .error cause => throw (.readback cause)
            | .ok slots =>
              if exact : slots = input.slots then
                return ⟨wire, ⟨plannedFile, bound, group, planned, assembled, opened, checked, agrees, exact ▸ decoded⟩⟩
              else throw .readbackMismatch
          else throw .readbackMismatch

end Internal

/-- Emit the measured whole file and release it only after checked decoding of
its original page agrees with the exact ordered input slots and annotation. -/
def emit (limits : Limits) (input : Input) : Except Error Bytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer
