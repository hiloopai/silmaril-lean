module

public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Schema.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.ListPath.Chunk.Defs

/-! Original unindexed UNCOMPRESSED PLAIN V1 and V2 pages for a
checked primitive path. Levels and payload remain separate observations. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk

open RecursiveSchema.Chunk (Address)
open Repeated.Chunk (LevelBlock V2Sections)
open ListPath.Chunk (BindCause PageCause ScanLevels ScanWire SectionSource Sections State scan)

@[expose] public section

instance : ScanLevels Plan := ⟨Plan.maxRepetition, Plan.maxDefinition⟩

structure Limits extends RecursiveSchema.Chunk.Limits where
  maxSlots : Nat := 1024 * 1024

def Limits.payload (limits : Limits) : Repeated.Chunk.Limits :=
  { toLimits := limits.toLimits }

inductive Error where
  | group (ordinal : Nat)
  | column (address : Address) (cause : BindCause)
  | chunk (address : Address) (span : Footer.Span) (cause : ListPath.Chunk.ChunkCause)
  | page (address : Address) (ordinal byte : Nat) (start : State) (cause : PageCause)
  deriving DecidableEq, Repr

structure CarrierFor (physicalType : Footer.PhysicalType) (snapshot : Snapshot.Checked) (plan : Plan) (group column : Nat) where
  rowGroup : Footer.RowGroup
  chunk : Footer.ColumnChunk
  span : Footer.Span
  groupAt : snapshot.groupAt group = some rowGroup
  columnAt : rowGroup.columns[column]? = some chunk
  path : chunk.metadata.pathInSchema = plan.site.location.path
  physical : chunk.metadata.physicalType = physicalType
  codec : chunk.metadata.codec = 0
  encoding : RecursiveSchema.SupportedEncodings chunk.metadata
  offsets : chunk.metadata.dictionaryPageOffset = none ∧ chunk.metadata.indexPageOffset = none
  unindexed : Repeated.Chunk.Unindexed chunk
  counts : 0 ≤ chunk.metadata.numValues ∧ 0 ≤ rowGroup.numRows
  originalSpan : Page.columnSpan snapshot.footer.start chunk.metadata = some span

abbrev Carrier {physicalType : Footer.PhysicalType} {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column : Nat}
    (binding : Binding physicalType schemaLimits snapshot column) (group : Nat) :=
  CarrierFor physicalType snapshot binding.plan group column

def addressFor (plan : Plan) (group column : Nat) : Address :=
  ⟨group, column, plan.site.location.path⟩

def address {physicalType : Footer.PhysicalType} {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column : Nat}
    (binding : Binding physicalType schemaLimits snapshot column) (group : Nat) : Address :=
  addressFor binding.plan group column

abbrev ValueDecoder (α : Type) := Nat → Bytes → Except Plain.Error (List α)

variable {α : Type}

structure Decoded (α : Type) where
  sections : Sections
  repetitions : List Nat
  definitions : List Nat
  values : List (Option α)
  after : State
  deriving Repr

def Decoded.absent (decoded : Decoded α) : Nat := decoded.values.countP Option.isNone

def Decoded.close (decoded : Decoded α) : Decoded α := { decoded with after := decoded.after.close }

def mask (plan : Plan) (definitions : List Nat) : List Bool :=
  definitions.map (· == plan.maxDefinition)

def decodeSlots (decode : ValueDecoder α) (plan : Plan) (sections : Sections) (start : State) (ceiling : Nat)
    (reps defs : List Nat) (suffix : Bytes) : Except PageCause (Decoded α) := do
  let stop ← (scan plan plan.wrappers ceiling (reps.zip defs) start).mapError .level
  let present := mask plan defs
  let physical ← (decode (present.count true) suffix).mapError .plain
  let values ← (FlatPage.reconstruct present physical).mapError .alignment
  return ⟨sections, reps, defs, values, stop⟩

def stored (source : Bytes) (frame : Page.Frame) : SectionSource :=
  ⟨source, frame.payload, .file⟩

def decodeV1 (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) : Except PageCause (Decoded α) := do
  let info ← (RecursiveSchema.Chunk.admitPageWith true frame remaining).mapError .header
  let body ← (Repeated.Chunk.readV1Body limits.payload .uncompressed source frame).mapError ListPath.Chunk.v1Error
  let reps ← (Repeated.Chunk.readLevels limits.levels plan.maxRepetition info.numValues body).mapError .repetition
  let defs ← (Repeated.Chunk.readLevels limits.levels plan.maxDefinition info.numValues reps.tail).mapError .definition
  decodeSlots decode plan (ListPath.Chunk.sections (stored source frame) body reps defs) start ceiling
    reps.levels defs.levels defs.tail

def decodeV2 (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) : Except PageCause (Decoded α) := do
  let info ← (Repeated.Chunk.admitV2Page .uncompressed frame remaining).mapError .v2
  let parts ← (Repeated.Chunk.readV2SectionsWith limits.toLimits plan.maxRepetition plan.maxDefinition
    source frame info).mapError .v2
  let raw := Repeated.Chunk.bytesAt source parts.spans.values
  let suffix ← (Repeated.Chunk.readV2SuffixWith limits.payload .uncompressed frame info raw none).mapError .v2
  let decoded ← Repeated.Chunk.checkV2Counts info parts.repetitions start.slots PageCause.v2 Decoded.absent fun _ =>
    decodeSlots decode plan (.ofV2 parts.spans) start.close ceiling parts.repetitions parts.definitions suffix
  return decoded.close

def decodePage (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) : Except PageCause (Decoded α) :=
  match frame.value.kind with
  | .dataV2 _ => decodeV2 decode limits plan source frame start remaining ceiling
  | _ => decodeV1 decode limits plan source frame start remaining ceiling

structure SlotsWire (decode : ValueDecoder α) (plan : Plan) (suffix : Bytes) (start : State) (ceiling : Nat)
    (sections : Sections) (reps defs : List Nat) (decoded : Decoded α) : Prop where
  sectionsExact : decoded.sections = sections
  repetitions : decoded.repetitions = reps
  definitions : decoded.definitions = defs
  ancestry : ScanWire plan plan.wrappers ceiling start (reps.zip defs) decoded.after
  present : decoded.values.map Option.isSome = mask plan defs
  physical : decode ((mask plan defs).count true) suffix = .ok (decoded.values.filterMap id)

structure V1Wire (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) (decoded : Decoded α) : Prop where
  original : ∃ (info : Page.DataV1) (body : Bytes) (reps defs : LevelBlock),
    frame.value.kind = .dataV1 info ∧ info.encoding = 0 ∧
    info.definitionLevelEncoding = 3 ∧ info.repetitionLevelEncoding = 3 ∧
    info.numValues ≤ remaining ∧
    Repeated.Chunk.V1BodyWire limits.payload .uncompressed source frame body ∧
    ListPath.Chunk.SectionsWire limits.levels plan info.numValues (stored source frame)
      decoded.sections reps.levels defs.levels defs.tail ∧
    reps.levels.length = info.numValues ∧ defs.levels.length = info.numValues ∧
    SlotsWire decode plan defs.tail start ceiling decoded.sections reps.levels defs.levels decoded

structure V2Wire (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) (decoded : Decoded α) : Prop where
  original : ∃ (info : Page.DataV2) (parts : V2Sections) (checked : Decoded α),
    frame.value.kind = .dataV2 info ∧ info.encoding = 0 ∧ info.numValues ≤ remaining ∧
    frame.value.uncompressedSize = frame.value.compressedSize ∧
    Repeated.Chunk.V2SectionsWireWith limits.toLimits plan.maxRepetition plan.maxDefinition source frame info parts ∧
    Repeated.Chunk.v2LevelBytes info + (Repeated.Chunk.bytesAt source parts.spans.values).length =
      frame.value.uncompressedSize ∧
    parts.repetitions.head?.getD 0 = 0 ∧ parts.repetitions.count 0 = info.numRows ∧
    decoded.absent = info.numNulls ∧
    SlotsWire decode plan (Repeated.Chunk.bytesAt source parts.spans.values) start.close ceiling
      (.ofV2 parts.spans) parts.repetitions parts.definitions checked ∧
    decoded = checked.close

inductive DataWire (decode : ValueDecoder α) (limits : Limits) (plan : Plan) (source : Bytes) (frame : Page.Frame)
    (start : State) (remaining ceiling : Nat) (decoded : Decoded α) : Prop where
  | v1 : V1Wire decode limits plan source frame start remaining ceiling decoded →
      DataWire decode limits plan source frame start remaining ceiling decoded
  | v2 : V2Wire decode limits plan source frame start remaining ceiling decoded →
      DataWire decode limits plan source frame start remaining ceiling decoded

structure ObservedPage (α : Type) where
  frame : Page.Frame
  start : State
  decoded : Decoded α
  deriving Repr

structure Observation (α : Type) where
  pages : List (ObservedPage α)
  stop : State
  deriving Repr

def Observation.frames (observation : Observation α) : List Page.Frame :=
  observation.pages.map ObservedPage.frame

end

private def require (condition : Prop) [Decidable condition] (error : Error) :
    Except Error (PLift condition) :=
  if valid : condition then .ok ⟨valid⟩ else .error error

public def bindFor (physicalType : Footer.PhysicalType) (snapshot : Snapshot.Checked) (plan : Plan) (group column : Nat) :
    Except Error (CarrierFor physicalType snapshot plan group column) := do
  let fail := Error.column (addressFor plan group column)
  match found : snapshot.groupAt group with
  | none => throw (.group group)
  | some rowGroup =>
    match original : rowGroup.columns[column]? with
    | none => throw (fail .association)
    | some chunk =>
      let ⟨path⟩ ← require (chunk.metadata.pathInSchema = plan.site.location.path) (fail .association)
      let ⟨physical⟩ ← require (chunk.metadata.physicalType = physicalType) (fail .association)
      let ⟨codec⟩ ← require (chunk.metadata.codec = 0) (fail (.codec chunk.metadata.codec))
      let ⟨encodings⟩ ← require (RecursiveSchema.SupportedEncodings chunk.metadata) (fail (.encodings chunk.metadata.encodings))
      let ⟨offsets⟩ ← require (chunk.metadata.dictionaryPageOffset = none ∧ chunk.metadata.indexPageOffset = none)
        (fail .pageOffsets)
      let ⟨unindexed⟩ ← require (Repeated.Chunk.Unindexed chunk) (fail .pageIndex)
      let ⟨counts⟩ ← require (0 ≤ chunk.metadata.numValues ∧ 0 ≤ rowGroup.numRows) (fail .counts)
      match extent : Page.columnSpan snapshot.footer.start chunk.metadata with
      | none => throw (fail .span)
      | some span => return ⟨rowGroup, chunk, span, found, original, path, physical, codec, encodings,
        offsets, unindexed, counts, extent⟩

public def bind {physicalType : Footer.PhysicalType} {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked} {column : Nat}
    (binding : Binding physicalType schemaLimits snapshot column) (group : Nat) :
    Except Error (Carrier binding group) :=
  bindFor physicalType snapshot binding.plan group column

@[expose] public section

variable {α : Type} {physicalType : Footer.PhysicalType} {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}

def decodeFrames (decode : ValueDecoder α) (limits : Limits) (carrier : CarrierFor physicalType snapshot plan group column) :
    List Page.Frame → Nat → State → List (ObservedPage α) → Except Error (Observation α)
  | [], _, finish, reversed => .ok ⟨reversed.reverse, finish⟩
  | frame :: frames, ordinal, start, reversed => do
    let decoded ← (decodePage decode limits plan snapshot.bytes frame start
      (carrier.chunk.metadata.numValues.toNat - start.slots) carrier.rowGroup.numRows.toNat).mapError
        (.page (addressFor plan group column) ordinal frame.header.start start)
    decodeFrames decode limits carrier frames (ordinal + 1) decoded.after (⟨frame, start, decoded⟩ :: reversed)

def checkTotals (carrier : CarrierFor physicalType snapshot plan group column) (frames : List Page.Frame)
    (observation : Observation α) : Except Error (Observation α) :=
  let metadata := carrier.chunk.metadata
  let fail := Error.chunk (addressFor plan group column) carrier.span
  if observation.stop.slots ≠ metadata.numValues.toNat then
    .error (fail (.slotCount metadata.numValues.toNat observation.stop.slots))
  else if observation.stop.rows ≠ carrier.rowGroup.numRows.toNat then
    .error (fail (.rowCount carrier.rowGroup.numRows.toNat observation.stop.rows))
  else
    let stored := Repeated.Chunk.storedChunkBytes frames
    let raw := Repeated.Chunk.rawChunkBytes frames
    if metadata.totalCompressedSize ≠ Int.ofNat stored then .error (fail (.storedSize metadata.totalCompressedSize stored))
    else if metadata.totalUncompressedSize ≠ Int.ofNat raw then .error (fail (.rawSize metadata.totalUncompressedSize raw))
    else .ok observation

/-- Validate an original selected primitive chunk with its own original
addresses and declared counts. -/
def read (decode : ValueDecoder α) (limits : Limits) (carrier : CarrierFor physicalType snapshot plan group column) : Except Error (Observation α) := do
  let fail := Error.chunk (addressFor plan group column) carrier.span
  if carrier.span.stop - carrier.span.start > limits.maxChunkBytes then throw (fail .chunkLimit)
  if carrier.chunk.metadata.numValues.toNat > limits.maxSlots then throw (fail .slotLimit)
  if carrier.rowGroup.numRows.toNat > limits.maxRows then throw (fail .rowLimit)
  let frames ← (Page.readChunk limits.framing snapshot.bytes carrier.span).mapError (fail ∘ .framing)
  let observation ← decodeFrames decode limits carrier frames 0 {} []
  checkTotals carrier frames observation

inductive Chain (decode : ValueDecoder α) (limits : Limits) (carrier : CarrierFor physicalType snapshot plan group column) :
    State → State → List Page.Frame → List (ObservedPage α) → Prop where
  | nil (state : State) : Chain decode limits carrier state state [] []
  | cons {start frame decoded frames pages stop} :
      DataWire decode limits plan snapshot.bytes frame start
        (carrier.chunk.metadata.numValues.toNat - start.slots) carrier.rowGroup.numRows.toNat decoded →
      Chain decode limits carrier decoded.after stop frames pages →
      Chain decode limits carrier start stop (frame :: frames) (⟨frame, start, decoded⟩ :: pages)

structure Wire (decode : ValueDecoder α) (limits : Limits) (carrier : CarrierFor physicalType snapshot plan group column) (output : Observation α) : Prop where
  original : Page.readChunk limits.framing snapshot.bytes carrier.span = .ok output.frames
  spans : Page.Chain carrier.span carrier.span.start carrier.span.stop output.frames
  checked : Chain decode limits carrier {} output.stop output.frames output.pages
  slots : output.stop.slots = carrier.chunk.metadata.numValues.toNat
  rows : output.stop.rows = carrier.rowGroup.numRows.toNat
  stored : carrier.chunk.metadata.totalCompressedSize = Int.ofNat (Repeated.Chunk.storedChunkBytes output.frames)
  raw : carrier.chunk.metadata.totalUncompressedSize = Int.ofNat (Repeated.Chunk.rawChunkBytes output.frames)
  byteLimit : carrier.span.stop - carrier.span.start ≤ limits.maxChunkBytes
  slotLimit : carrier.chunk.metadata.numValues.toNat ≤ limits.maxSlots
  rowLimit : carrier.rowGroup.numRows.toNat ≤ limits.maxRows

end

end Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk
