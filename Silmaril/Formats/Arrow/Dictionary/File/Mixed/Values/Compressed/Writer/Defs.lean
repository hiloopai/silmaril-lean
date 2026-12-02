module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Writer.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Writer.Defs

/-! Shared typed preparation and canonical indexed layout for compressed files. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Writer

open File.Writer.Internal (AssemblyOf checkMetadataSize frame)
open Many.Writer.Internal (assembleFramesUsing footerSizeFor)
open Stream.Many.Writer.Internal (schemaFeatureExtra schemaPayloadWithFeature)
open Stream.Mixed.Signed.Writer.Internal (RecordPlan prepareRecordList)
open Stream.Mixed.Values (physical)
open Stream.Mixed.Values.Writer (basesOf)
open Stream.Mixed.Values.Writer.Internal (fragment prepareBasesWith schemaPayloadSize)
open Stream.Mixed.Values.Compressed.Writer (FramePlan)
open Values.Writer (Input)

abbrev Assembly := AssemblyOf Lz4MixedValueFileFooter

/-- Price the full-base file layout and the typed structural checks.
The frame encoder accounts for the exact physical buffers separately. -/
def prepare (logical : Stream.Mixed.Values.Limits) (input : Input) :
    Except Stream.Mixed.Values.Writer.Error (List RecordPlan × Nat) := do
  if !(input.records.drop logical.stream.ipc.batches).isEmpty then
    throw (.shape (.shape (.encoding (.wire (.limit .batches)))))
  let count := input.records.length
  let (initial, _) ← prepareBasesWith logical input.columns
    (fun _ dictionaries => Many.Internal.layoutWork (dictionaries + count))
  let (plans, remaining) ← (prepareRecordList logical (input.fields.map physical) input.records 0 initial)
    |>.mapError .shape
  return (plans, remaining.work)

def ordinal : Many.BlockRole → Nat
  | .dictionary n | .record n => n

structure Framing (State Error : Type) where
  metadataError : File.Writer.Error → Error
  wireLimit : Nat → Nat → Error
  mismatch : Error
  initial : Nat → State
  wireLeft : State → Nat
  encode : Arrow.Limits → Many.BlockRole → State → FramePlan → Except Error (FileWriter.RecordFrame × State)

/-- Reserve both Schema copies and the footer vectors, then emit dictionaries
and records in their supplied vector orders using measured frame extents. -/
def assembleUsing {σ ε δ : Type} (framing : Framing σ ε) (limits : Values.Limits)
    (encodeDictionary : Arrow.Limits → Nat → σ → δ → Except ε (FileWriter.RecordFrame × σ))
    (fields : List MixedValueField) (dictionaries : List δ) (plans : List RecordPlan) : Except ε Assembly := do
  let ipc := (Many.narrow limits fields.length).ipc
  let payloadSize := schemaPayloadSize fields + schemaFeatureExtra
  let schemaSize := 48 + payloadSize
  let footerSize := footerSizeFor payloadSize dictionaries.length plans.length
  (checkMetadataSize ipc schemaSize).mapError framing.metadataError
  (checkMetadataSize ipc footerSize).mapError framing.metadataError
  let capacity := min limits.file.wireBytes (2^63 - 1)
  let overhead := 8 + 8 + schemaSize + 8 + footerSize + 10
  if capacity < overhead then throw (framing.wireLimit overhead capacity)
  let mut state := framing.initial (capacity - overhead)
  let mut dictionaryBytes := limits.dictionaryBytes
  let mut encodedDictionaries := []
  for (update, n) in dictionaries.zipIdx do
    let dictionaryIpc := { ipc with bodyBytes := min ipc.bodyBytes dictionaryBytes }
    let (encoded, next) ← encodeDictionary dictionaryIpc n state update
    encodedDictionaries := encoded :: encodedDictionaries
    dictionaryBytes := dictionaryBytes - encoded.bodyLength
    state := next
  let mut encodedRecords := []
  for (plan, n) in plans.zipIdx do
    let (encoded, next) ← framing.encode ipc (.record n) state (.record plan)
    encodedRecords := encoded :: encodedRecords
    state := next
  let payload := schemaPayloadWithFeature 2 (fields.map fragment)
  let schema := frame (MetadataWriter.Wire.messagePrefix 1 60 0 ++ payload) KBytes.empty
  if schema.len ≠ 8 + schemaSize then throw framing.mismatch
  let plan := assembleFramesUsing 12 schema payload (Lz4MixedValueFileFooter.mk true fields)
    encodedDictionaries.reverse encodedRecords.reverse
  if plan.footerLength ≠ footerSize || plan.bytes.len ≠ capacity - framing.wireLeft state then
    throw framing.mismatch
  return plan

def assemble {σ ε : Type} (framing : Framing σ ε) (limits : Values.Limits)
    (input : Input) (plans : List RecordPlan) : Except ε Assembly :=
  assembleUsing framing limits
    (fun ipc n state (id, values) => framing.encode ipc (.dictionary n) state (.base id values))
    input.fields (basesOf input.columns) plans

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Writer
