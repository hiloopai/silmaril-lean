module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Defs

/-! # Feather V2: checked reading over a record-codec collection

A `CheckedRecordCodec` pairs a `RecordCodec` with a checked reader for one
record block under it. `readFileWith collection` reads the footer index,
then each block in footer order:

1. it reads the block's envelope and the record's own codec slot
   (`readBodyCodec` on the metadata slice);
2. an absent slot is read by the existing uncompressed reader `readPlain`;
3. a present id is read by the first checked record codec for that id. An id
   with none is rejected with `unsupported`.

Each codec keeps its own preflight. The default checked codecs run the
existing readers unchanged: `Lz4.readRecord` (with its body budgets) and
`Zstd.readRecord`. The latter is `BodyCompression.readBatch`, with the ZSTD
reader's own expansion, frame-work, buffer and compressed byte budgets and
its source guards. Nothing here is rebuilt from `zstdEntry` or from the
generic body reader.

`Mixed.readFile` tries the three codecs in turn instead. `Checked.Thms`
proves that both readers succeed together on the default collection, with
the same tables and corresponding codecs. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

/-- The failure of a checked record codec. -/
inductive CodecFailure where
  | lz4 (cause : Lz4.RecordError)
  | zstd (cause : Zstd.RecordError)
  | other (message : String)
  deriving DecidableEq, Repr

/-- A record codec and a checked reader for one record block under it
(input, schema size, fields, block). -/
structure CheckedRecordCodec where
  record : RecordCodec
  read : KBytes → Nat → List Field → FileBlock → Except CodecFailure (List Row)

/-- The reader only returns rows of the record witness, for well-formed
inputs. -/
def CheckedRecordCodec.Sound (checked : CheckedRecordCodec) : Prop :=
  ∀ input schemaSize fields block rows, input.wf = true →
    checked.read input schemaSize fields block = .ok rows →
    checked.record.Wire input schemaSize fields block rows

def lookupChecked (collection : List CheckedRecordCodec) (codec : Nat) :
    Option CheckedRecordCodec :=
  collection.find? (·.record.codec == codec)

inductive SlotError where
  | envelope (cause : Arrow.Error)
  | notMetadata
  | metadata (cause : BodyCompression.MetadataError)
  deriving DecidableEq, Repr

/-- The codec slot a record block names. -/
def readSlot (ipc : Arrow.Limits) (input : KBytes) (block : FileBlock) :
    Except SlotError (Option Nat) :=
  match readEnvelope ipc input block.offset with
  | .error cause => .error (.envelope cause)
  | .ok .eos => .error .notMetadata
  | .ok (.metadata size) =>
    (BodyCompression.readBodyCodec ipc (input.slice (block.offset + 8) size)).mapError .metadata

inductive CollectionError where
  | index (cause : Arrow.Error)
  | slot (ordinal : Nat) (cause : SlotError)
  | plain (ordinal : Nat) (cause : Arrow.Error)
  | unsupported (ordinal codec : Nat)
  | codec (ordinal codec : Nat) (cause : CodecFailure)
  deriving DecidableEq, Repr

def readRecordWith (collection : List CheckedRecordCodec) (observation : ObservationLimits)
    {input : KBytes} (index : Index input) (ordinal : Nat) (block : FileBlock)
    (member : block ∈ index.footer.blocks) : Except CollectionError (List Row × Option Nat) := do
  match ← (readSlot observation.ipc input block).mapError (.slot ordinal) with
  | none =>
    let rows ← (readPlain observation index block member).mapError (.plain ordinal)
    return (rows, none)
  | some codec =>
    let some checked := lookupChecked collection codec | throw (.unsupported ordinal codec)
    let rows ← (checked.read input (index.schemaEnd - 16) index.footer.fields block).mapError
      (.codec ordinal codec)
    return (rows, some codec)

def readRecordsWith (collection : List CheckedRecordCodec) (observation : ObservationLimits)
    {input : KBytes} (index : Index input) :
    Nat → List {block // block ∈ index.footer.blocks} →
      Except CollectionError (List (List Row) × List (Option Nat))
  | _, [] => .ok ([], [])
  | ordinal, block :: blocks => do
    let (rows, slot) ← readRecordWith collection observation index ordinal block.val
      block.property
    let (rest, slots) ← readRecordsWith collection observation index (ordinal + 1) blocks
    return (rows :: rest, slot :: slots)

def readFileWith (collection : List CheckedRecordCodec) (observation : ObservationLimits)
    (input : KBytes) : Except CollectionError (AbstractTable × List (Option Nat)) := do
  let index ← (FileReader.readIndex observation.ipc input).mapError .index
  let (batches, slots) ← readRecordsWith collection observation index 0
    index.footer.blocks.attach
  return (⟨index.footer.fields, batches⟩, slots)

/-! ## The default checked codecs -/

/-- LZ4_FRAME read by the existing `Lz4.readRecord`. -/
def lz4Checked (limits : Limits) : CheckedRecordCodec where
  record := lz4Record limits
  read input _ fields block := (Lz4.readRecord limits.lz4 input fields block).mapError .lz4

/-- ZSTD read by the existing `Zstd.readRecord`, with its own preflight. -/
def zstdChecked (limits : Limits) : CheckedRecordCodec where
  record := zstdRecord limits.zstdBatch
  read input schemaSize fields block :=
    (Zstd.readRecord limits.zstdBatch input schemaSize fields block).mapError .zstd

def standardChecked (limits : Limits) : List CheckedRecordCodec :=
  [lz4Checked limits, zstdChecked limits]

end Silmaril.Formats.Feather.V2.Mixed
