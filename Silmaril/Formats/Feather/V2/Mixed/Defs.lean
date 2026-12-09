module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
public import Silmaril.Formats.Feather.V2.Zstd.Defs

/-! # Feather V2: per-record codec policy

Arrow IPC names the body compression in each RecordBatch message, so one file
may mix codecs across records. `Mixed.WholeWire limits input table codecs`
keeps the outer witnesses of `V2.WholeWire`. Each indexed block, in order,
satisfies the record witness of the codec recorded at its position in
`codecs`:

* `.uncompressed`: `V2.RecordWire`;
* `.lz4Frame`: `Lz4.RecordWire`;
* `.zstd`: `Zstd.RecordWire`.

Each record witness reads its codec from that record's own metadata, so a
block cannot satisfy the witness of a codec its message does not name.

`RelWith allowed` admits a file when every record's codec passes the policy
`allowed`. `Rel` admits every codec. Mixed files are a different relation from
`HomogeneousJoin`, the union of the three single-codec points:
`Mixed/Thms.lean` proves `HomogeneousJoin ≤ Rel`, and that a mixed witness
with one repeated codec is exactly a homogeneous one. The fixture in
`Mixed/Examples.lean` is in `Rel` and not in `HomogeneousJoin`. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

structure Limits where
  observation : ObservationLimits := {}
  lz4Body : BodyCompression.Lz4Frame.Limits := {}
  zstd : BodyCompression.Limits := {}
  deriving Repr

/-- The LZ4 point's limits, sharing the observation limits. -/
def Limits.lz4 (limits : Limits) : Lz4.Limits := ⟨limits.observation, limits.lz4Body⟩

/-- The Zstd point's limits, sharing the observation limits. -/
def Limits.zstdBatch (limits : Limits) : Zstd.Limits :=
  { limits.zstd with observation := limits.observation }

/-- One block under one codec. -/
inductive BlockWire (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) : BodyCodec → Prop where
  | uncompressed : Nonempty (V2.RecordWire limits.observation input fields block rows) →
      BlockWire limits input schemaSize fields block rows .uncompressed
  | lz4Frame : Nonempty (Lz4.RecordWire limits.lz4 input fields block rows) →
      BlockWire limits input schemaSize fields block rows .lz4Frame
  | zstd : Nonempty (Zstd.RecordWire limits.zstdBatch input schemaSize fields block rows) →
      BlockWire limits input schemaSize fields block rows .zstd

/-- Every indexed block, in order, with its observation and codec. -/
inductive RecordsWire (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) : List FileBlock → List (List Row) → List BodyCodec → Prop where
  | nil : RecordsWire limits input schemaSize fields [] [] []
  | cons {block : FileBlock} {blocks : List FileBlock} {rows : List Row}
      {observations : List (List Row)} {codec : BodyCodec} {codecs : List BodyCodec} :
      BlockWire limits input schemaSize fields block rows codec →
      RecordsWire limits input schemaSize fields blocks observations codecs →
      RecordsWire limits input schemaSize fields (block :: blocks) (rows :: observations)
        (codec :: codecs)

structure WholeWire (limits : Limits) (input : KBytes) (table : AbstractTable)
    (codecs : List BodyCodec) where
  span : FooterSpan input
  footer : FileFooter
  schema : SchemaWire limits.observation.ipc input
  footerRead : readFileFooter limits.observation.ipc (input.slice span.start span.length) =
    .ok footer
  footerSpan : readFooterSpan limits.observation.ipc input = .ok span
  schemaMatches : footer.fields = schema.fields
  footerBlocks : BlocksFit span.start (16 + schema.size) footer.blocks
  eos : readEnvelope limits.observation.ipc input (span.start - 8) = .ok Envelope.eos
  records : RecordsWire limits input schema.size footer.fields footer.blocks table.batches codecs
  fieldsExact : table.fields = footer.fields

/-- A per-record codec policy. -/
def RelWith (allowed : BodyCodec → Bool) (limits : Limits) (input : KBytes)
    (table : AbstractTable) : Prop :=
  ∃ codecs, Nonempty (WholeWire limits input table codecs) ∧ ∀ codec ∈ codecs, allowed codec

def Rel (limits : Limits) (input : KBytes) (table : AbstractTable) : Prop :=
  RelWith (fun _ => true) limits input table

/-- The union of the three single-codec points. -/
def HomogeneousJoin (limits : Limits) (input : KBytes) (table : AbstractTable) : Prop :=
  V2.Rel limits.observation input table ∨ Lz4.Rel limits.lz4 input table ∨
    Zstd.Rel limits.zstdBatch input table

/-! ## A checker

Each block is tried uncompressed, then as BUFFER/LZ4_FRAME, then as
BUFFER/ZSTD. A block fails only when all three fail. -/

inductive Error where
  | index (cause : Arrow.Error)
  | record (ordinal : Nat) (uncompressed : Arrow.Error) (lz4 : Lz4.RecordError)
      (zstd : Zstd.RecordError)
  deriving DecidableEq, Repr

def readPlain (limits : ObservationLimits) {input : KBytes} (index : Index input)
    (block : FileBlock) (member : block ∈ index.footer.blocks) :
    Except Arrow.Error (List Row) := do
  let frame ← index.readBlock limits.ipc block member
  decodeBatch limits frame

def readRecord (limits : Limits) {input : KBytes} (index : Index input) (ordinal : Nat)
    (block : FileBlock) (member : block ∈ index.footer.blocks) :
    Except Error (List Row × BodyCodec) :=
  match readPlain limits.observation index block member with
  | .ok rows => .ok (rows, .uncompressed)
  | .error plain =>
    match Lz4.readRecord limits.lz4 input index.footer.fields block with
    | .ok rows => .ok (rows, .lz4Frame)
    | .error lz4 =>
      match Zstd.readRecord limits.zstdBatch input (index.schemaEnd - 16) index.footer.fields
          block with
      | .ok rows => .ok (rows, .zstd)
      | .error zstd => .error (.record ordinal plain lz4 zstd)

def readRecords (limits : Limits) {input : KBytes} (index : Index input) :
    Nat → List {block // block ∈ index.footer.blocks} →
      Except Error (List (List Row) × List BodyCodec)
  | _, [] => .ok ([], [])
  | ordinal, block :: blocks => do
    let (rows, codec) ← readRecord limits index ordinal block.val block.property
    let (rest, codecs) ← readRecords limits index (ordinal + 1) blocks
    return (rows :: rest, codec :: codecs)

def readFile (limits : Limits) (input : KBytes) :
    Except Error (AbstractTable × List BodyCodec) := do
  let index ← (FileReader.readIndex limits.observation.ipc input).mapError .index
  let (batches, codecs) ← readRecords limits index 0 index.footer.blocks.attach
  return (⟨index.footer.fields, batches⟩, codecs)

end Silmaril.Formats.Feather.V2.Mixed
