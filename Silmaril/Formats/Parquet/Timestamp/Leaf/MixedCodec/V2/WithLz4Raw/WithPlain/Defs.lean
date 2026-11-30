module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarAndDictionary.Defs

/-! Opt-in dictionary-free LZ4_RAW PLAIN V2 groups in the checked mixed TIMESTAMP reader. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain

structure Limits where
  existing : WithLz4Raw.Limits := {}
  maxStoredPageBytes : Nat := 16 * 1024 * 1024
  maxExpandedPageBytes : Nat := 16 * 1024 * 1024

abbrev Selection := WithLz4Raw.Selection
abbrev openLeaf := WithLz4Raw.openLeaf
abbrev openBound := WithLz4Raw.openBound

/-- Tighten the common page byte bounds only in the codec-7 PLAIN branch. -/
def Limits.plainLeaf (limits : Limits) (leaf : Leaf.Limits) : Leaf.Limits :=
  { leaf with page := { leaf.page with
      compressedBytes := min leaf.page.compressedBytes limits.maxStoredPageBytes
      uncompressedBytes := min leaf.page.uncompressedBytes limits.maxExpandedPageBytes } }

/-- Classify the original selected column. The chosen reader checks its full admission. -/
def usesPlain (metadata : Footer.ColumnMetadata) : Bool :=
  metadata.codec == Payload.Codec.lz4Raw.id && metadata.dictionaryPageOffset.isNone

/-- Keep the original modern admission proof when choosing the strict PLAIN policy. -/
def plainProfile (selection : Selection) : Except Leaf.Error (ScalarDispatch.Profile selection.val) :=
  if optional : selection.val.binding.leaf.repetition = some .optional then
    .ok (.lz4RawPlain ⟨optional, selection.property⟩)
  else if required : selection.val.binding.leaf.repetition = some .required then
    .ok (.lz4RawRequiredPlain ⟨required, selection.property⟩)
  else .error .schemaLevels

/-- Reuse the strict scalar frame walk. A rejected header keeps its original
position, using the same bounded framing-error locator as the dictionary route. -/
def checkPlainGroup (leaf : Leaf.Limits) (bound : Bound) (profile : ScalarDispatch.Profile bound) (index : Nat) :
    Except Leaf.Error ScalarDispatch.CheckedGroup :=
  match ScalarDispatch.checkGroupWith leaf bound profile index with
  | .error (.framing cause) => do
    let chunk ← profile.selectChunk leaf index
    .error (Lz4Raw.Dictionary.V1.locateFramingError leaf.framing bound.snapshot.bytes chunk.span cause)
  | result => result

/-- Check page version at the reached original frame, then use the shared
CRC and exact PLAIN decoder with the original codec and footer declarations. -/
def decodeV2Page (limits : ScalarPage.Limits) (bound : Bound) (metadata : Footer.ColumnMetadata)
    (frame : Parquet.Page.Frame) (ordinal : Nat) : Except Leaf.Error (List (Option Int64)) :=
  match frame.value.kind with
  | .dataV2 _ => ScalarDispatch.decodePage {} limits bound metadata.codec metadata.encodings frame ordinal
  | _ => .error (.scalarDispatchPage ordinal frame.header.start .unsupportedPage)

def readPlainGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error (Slots selection.val) := do
  let leaf := limits.plainLeaf leafLimits
  let bound := selection.val
  let profile ← plainProfile selection
  let group ← checkPlainGroup leaf bound profile index
  let pages ← group.frames.zipIdx.mapM fun (frame, ordinal) =>
    decodeV2Page leaf.page bound group.chunk.column.metadata frame ordinal
  return pages.flatten.map (Option.map bound.binding.descriptor.decode)

/-- A codec-7 chunk with no dictionary offset takes the strict V2 PLAIN route.
All other selected columns use the existing mixed-codec reader. -/
def readGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except GroupError (Slots selection.val) := do
  let column ← (ScalarAndDictionary.selectedColumn selection.val index).mapError .selection
  if usesPlain column.metadata then
    (readPlainGroup limits leafLimits selection index).mapError .lz4Raw
  else
    WithLz4Raw.readGroup limits.existing leafLimits selection index

def trace (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    Arrow.Events.Trace (Events.schema selection.val) Events.Cell SourceError :=
  V2.traceUsing selection.val (readGroup limits leafLimits selection) .groupFailure

def convert (limits : Limits) (inputLimits : Events.ToIpc.Limits) (output : Arrow.ObservationLimits)
    (input : Bytes) (ordinal : Nat) : Except Error KBytes := do
  let selection ← (openBound inputLimits input ordinal).mapError .openFailure
  V2.emitUsing output selection.val (trace limits inputLimits.leaf selection) .source .closed .writer

/-- Original scalar PLAIN frames in order, each with a V2 header and exact
checked CRC, level, value and signed-slot evidence. -/
def PlainGroupWire (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection)
    (index : Nat) (slots : Slots selection.val) : Prop :=
  let leaf := limits.plainLeaf leafLimits
  let bound := selection.val
  ∃ profile group pages, plainProfile selection = .ok profile ∧
    ScalarDispatch.checkGroupWith leaf bound profile index = .ok group ∧
    ScalarAndDictionary.selectedColumn bound index = .ok group.chunk.column ∧
    group.chunk.column.metadata.codec = 7 ∧ group.chunk.column.metadata.dictionaryPageOffset = none ∧
    (∀ frame ∈ group.frames, ∃ header, frame.value.kind = .dataV2 header) ∧
    List.Forall₂ (ScalarDispatch.PlainWire leaf.page bound 7) group.frames pages ∧
    slots.map Option.isSome = pages.flatten.map Option.isSome ∧
    slots.map (Option.map Silmaril.Numeric.Timestamp.Ticks.ticks) = pages.flatten.map (Option.map Int64.toInt) ∧
    slots.length = group.chunk.group.numRows.toNat

inductive GroupWire (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection)
    (index : Nat) (slots : Slots selection.val) : Prop where
  | plain (wire : PlainGroupWire limits leafLimits selection index slots)
  | existing {column : Footer.ColumnChunk}
      (selected : ScalarAndDictionary.selectedColumn selection.val index = .ok column)
      (other : usesPlain column.metadata = false)
      (wire : WithLz4Raw.GroupWire limits.existing leafLimits selection index slots)

end Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw.WithPlain
