module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Defs

/-! Ordered flat modern TIMESTAMP DELTA_BINARY_PACKED DataPage V1 groups. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups

open FlatInt32Writer

structure Input where
  name : String
  descriptor : Timestamp.Descriptor
  nullable : Bool
  groups : List (List (Option Int64))

def Input.single (input : Input) (slots : List (Option Int64)) : Writer.Input :=
  ⟨input.name, input.descriptor, input.nullable, slots⟩

def Input.rows (input : Input) : Nat := (input.groups.map List.length).sum

structure Limits where
  writer : Writer.Limits := {}
  maxGroups : Nat := 4096
  maxTotalRows : Nat := 1024 * 1024

inductive Error where
  | schemaLimit
  | emptyFile
  | groupLimit
  | totalRows
  | group (ordinal : Nat) (cause : Writer.Error)
  | fileLimit
  | footer (cause : Compact.Error)
  | extent
  | openReadback (cause : Leaf.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

namespace Internal

structure Placed where
  start : Nat
  page : Writer.Internal.PagePlan

def Placed.stop (placed : Placed) : Nat := placed.start + placed.page.size

def Placed.frame (placed : Placed) : Parquet.Page.Frame :=
  let bodyStart := placed.start + placed.page.header.length
  let body := placed.page.bodySize
  ⟨⟨body, body, none, .dataV1 ⟨placed.page.rows, 5, 3, 3⟩⟩,
    ⟨placed.start, bodyStart⟩, ⟨bodyStart, placed.stop⟩⟩

def Placed.index (placed : Placed) (input : Input) : Compact.ColumnIndex :=
  ⟨input.name, input.nullable, ⟨placed.start, placed.stop⟩⟩

structure Plan where
  pages : List Placed
  dataStop : Nat
  footer : Bytes

def Plan.footerSpan (plan : Plan) : Footer.Span :=
  ⟨plan.dataStop, plan.dataStop + plan.footer.length⟩

def fileCap (limits : Limits) : Nat := min limits.writer.maxFileBytes (2 ^ 63 - 1)

/-- Plan each fresh delta page and reserve its whole extent before body encoding. -/
def place (limits : Limits) (input : Input) :
    Nat → Nat → List (List (Option Int64)) → Except Error (List Placed × Nat)
  | start, _, [] => .ok ([], start)
  | start, ordinal, slots :: rest => do
    let page ← (Writer.Internal.planPage limits.writer (input.single slots)).mapError (.group ordinal)
    let placed : Placed := ⟨start, page⟩
    if fileCap limits < placed.stop + 8 then throw .fileLimit
    let (tail, stop) ← place limits input placed.stop (ordinal + 1) rest
    return (placed :: tail, stop)

/-- Bound the complete file and serialize its bounded footer before packing any page body. -/
def plan (limits : Limits) (input : Input) : Except Error Plan := do
  let footer := limits.writer.snapshot.footer
  if input.groups.isEmpty then throw .emptyFile
  if (input.groups.take (min limits.maxGroups footer.compact.maxCollectionSize + 1)).length >
      min limits.maxGroups footer.compact.maxCollectionSize then throw .groupLimit
  if input.rows > limits.maxTotalRows || input.rows ≥ 2 ^ 63 then throw .totalRows
  if footer.compact.maxCollectionSize < 2 ||
      max 6 input.name.utf8ByteSize > footer.compact.maxBinaryBytes then throw .schemaLimit
  let (pages, stop) ← place limits input 4 0 input.groups
  let cap := min (min footer.maxFooterBytes (2 ^ 32 - 1)) (fileCap limits - stop - 8)
  let schema : Compact.ColumnIndex := ⟨input.name, input.nullable, ⟨0, 0⟩⟩
  let footer ← (Compact.encodeGroupsWith cap [FromIpc.Internal.leaf input.descriptor schema]
    (Compact.groupWith Writer.Internal.chunk Compact.ColumnIndex.size)
    (pages.map fun placed => (placed.page.rows, [placed.index input]))).mapError .footer
  if footer.length > cap then throw .extent
  return ⟨pages, stop, footer⟩

def pageWire (input : Input) (placed : Placed) (slots : List (Option Int64)) : Except Error Bytes := do
  let levels := Writer.Internal.levelSection (input.single slots)
  let values := placed.page.scalar.wire
  if levels.length ≠ placed.page.levelSectionBytes || values.length ≠ placed.page.scalar.bytes then
    throw .extent
  return (placed.page.header.append levels).append values

def assemble (input : Input) (plan : Plan) : Except Error Bytes := do
  if plan.pages.length ≠ input.groups.length then throw .extent
  let pages ← (plan.pages.zip input.groups).mapM fun (page, slots) => pageWire input page slots
  let data := Bytes.ofList (pages.flatMap Bytes.toList)
  if 4 + data.length ≠ plan.dataStop then throw .extent
  let trailer := (Bytes.ofList (KBytes.unpack 4 plan.footer.length)).append Footer.magic
  return (((Footer.magic.append data).append plan.footer).append trailer)

/-- Bind the public reader's parsed footer and annotation to the assembled file. -/
def FileMatches (limits : Limits) (input : Input) (wire : Bytes) (plan : Plan) (bound : Leaf.Bound) : Prop :=
  wire.length ≤ fileCap limits ∧ bound.snapshot.bytes = wire ∧
  bound.snapshot.metadata.schema.length = 2 ∧ bound.snapshot.groupCount = input.groups.length ∧
  bound.snapshot.metadata.numRows = Int.ofNat input.rows ∧
  bound.binding.leaf.name = input.name ∧
  bound.binding.leaf.repetition = some (if input.nullable then .optional else .required) ∧
  bound.binding.descriptor.unit = input.descriptor.unit ∧
  bound.binding.descriptor.isAdjustedToUTC = input.descriptor.isAdjustedToUTC ∧
  bound.snapshot.footer = plan.footerSpan ∧ plan.footerSpan.stop + 8 = wire.length

instance (limits : Limits) (input : Input) (wire : Bytes) (plan : Plan) (bound : Leaf.Bound) :
    Decidable (FileMatches limits input wire plan bound) := by
  unfold FileMatches
  infer_instance

def GroupMatches (start : Nat) (placed : Placed) (slots : List (Option Int64))
    (checked : Delta.CheckedGroup) : Prop :=
  placed.start = start ∧ placed.page.rows = slots.length ∧ checked.frames = [placed.frame] ∧
  checked.chunk.span = ⟨start, placed.stop⟩ ∧
  checked.chunk.group.numRows = Int.ofNat slots.length ∧ checked.chunk.group.columns.length = 1 ∧
  checked.chunk.column.metadata.codec = 0 ∧ checked.chunk.column.metadata.encodings = [5, 3] ∧
  checked.chunk.column.metadata.dataPageOffset = Int.ofNat start ∧
  checked.chunk.column.metadata.numValues = Int.ofNat slots.length ∧
  checked.chunk.column.metadata.totalCompressedSize = Int.ofNat placed.page.size ∧
  checked.chunk.column.metadata.totalUncompressedSize = Int.ofNat placed.page.size

instance (start : Nat) (placed : Placed) (slots : List (Option Int64)) (checked : Delta.CheckedGroup) :
    Decidable (GroupMatches start placed slots checked) := by
  unfold GroupMatches
  infer_instance

end Internal

/-- One validated reader group per input group, in order and at its original span. -/
def GroupsWire (limits : Limits) (bound : Leaf.Bound) (stop : Nat) :
    Nat → Nat → List Internal.Placed → List (List (Option Int64)) → Prop
  | _, start, [], [] => start = stop
  | ordinal, start, placed :: pages, slots :: groups =>
    (∃ checked, Delta.checkGroup limits.writer.leaf bound ordinal = .ok checked ∧
      Internal.GroupMatches start placed slots checked ∧
      Delta.decodePage limits.writer.packed limits.writer.leaf.page bound 0 placed.frame 0 = .ok slots) ∧
    GroupsWire limits bound stop (ordinal + 1) placed.stop pages groups
  | _, _, _, _ => False

def FileWire (limits : Limits) (input : Input) (wire : Bytes) : Prop :=
  ∃ plan bound,
    Internal.plan limits input = .ok plan ∧ Internal.assemble input plan = .ok wire ∧
    Leaf.openLeaf limits.writer.snapshot wire 1 = .ok bound ∧
    Internal.FileMatches limits input wire plan bound ∧
    GroupsWire limits bound plan.dataStop 0 4 plan.pages input.groups

namespace Internal

def certifyGroups (limits : Limits) (bound : Leaf.Bound) (stop : Nat) :
    (ordinal start : Nat) → (pages : List Placed) → (groups : List (List (Option Int64))) →
    Except Error (PLift (GroupsWire limits bound stop ordinal start pages groups))
  | _, start, [], [] =>
    if exact : start = stop then .ok ⟨exact⟩ else .error .extent
  | ordinal, start, placed :: pages, slots :: groups => do
    match checked : Delta.checkGroup limits.writer.leaf bound ordinal with
    | .error cause => throw (.group ordinal (.readback cause))
    | .ok checkedGroup =>
      if matched : GroupMatches start placed slots checkedGroup then
        match decoded : Delta.decodePage limits.writer.packed limits.writer.leaf.page bound 0 placed.frame 0 with
        | .error cause => throw (.group ordinal (.readback cause))
        | .ok actual =>
          if exact : actual = slots then
            let tail ← certifyGroups limits bound stop (ordinal + 1) placed.stop pages groups
            return ⟨⟨⟨checkedGroup, checked, matched, exact ▸ decoded⟩, tail.down⟩⟩
          else throw (.group ordinal .readbackMismatch)
      else throw (.group ordinal .readbackMismatch)
  | _, _, _, _ => .error .extent

def emitChecked (limits : Limits) (input : Input) : Except Error {wire : Bytes // FileWire limits input wire} := do
  match planned : plan limits input with
  | .error cause => throw cause
  | .ok file =>
    match assembled : assemble input file with
    | .error cause => throw cause
    | .ok wire =>
      match opened : Leaf.openLeaf limits.writer.snapshot wire 1 with
      | .error cause => throw (.openReadback cause)
      | .ok bound =>
        if exact : FileMatches limits input wire file bound then
          let checked ← certifyGroups limits bound file.dataStop 0 4 file.pages input.groups
          return ⟨wire, ⟨file, bound, planned, assembled, opened, exact, checked.down⟩⟩
        else throw .readbackMismatch

end Internal

/-- Emit and certify one page per nonempty ordered group, preserving original ticks. -/
def emit (limits : Limits) (input : Input) : Except Error Bytes :=
  (Internal.emitChecked limits input).map Subtype.val

end Silmaril.Formats.Parquet.Timestamp.Leaf.Delta.Writer.Groups
