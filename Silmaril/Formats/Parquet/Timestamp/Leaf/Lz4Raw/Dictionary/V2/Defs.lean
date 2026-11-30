module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Defs

/-! Nullable modern TIMESTAMP in LZ4_RAW dictionary-backed Data Page V2 chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2

open Leaf.Dictionary (CheckedChunk DataPage FramedChunk atFrame)

structure Limits extends V1.Limits where
  indexBudget : Hybrid.Limits := ⟨1024 * 1024, 16 * 1024 * 1024⟩

abbrev Selection := V1.Selection
abbrev openLeaf := V1.openLeaf
abbrev openBound := V1.openBound

abbrev locateFramingError := V1.locateFramingError

def frameGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error FramedChunk :=
  match V1.frameGroup limits.toLimits leafLimits selection index with
  | .error (.framing cause) => do
    let bound := selection.val
    let chunk ← Leaf.Internal.selectChunkFor leafLimits bound (.lz4RawDictionary selection.property) index
    .error (locateFramingError leafLimits.framing bound.snapshot.bytes chunk.span cause)
  | result => result

def planData (bound : Bound) (frame : Parquet.Page.Frame) : Except DictionaryPageError DataPage :=
  match frame.value.kind with
  | .dictionary _ => .error .misplacedDictionary
  | .dataV2 header =>
    if Fallback.admits header.encoding then
      ((Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value).mapError .parameters).map
        (fun params => ⟨frame, params⟩)
    else .error (.encoding header.encoding)
  | _ => .error (.parameters .unsupportedPage)

/-- Only reference pages charge the expanded index suffix, including its
bit-width byte, and the number of indices for present slots. Preparation
checks the original mask against the advertised count before decoding indices. -/
def indexCharge (page : DataPage) : Nat × Nat :=
  match page.params.version with
  | .v2 nulls _ repetitions definitions _ =>
    if page.params.encoding = 8 then
      (page.params.sizes.uncompressed - (repetitions + definitions), page.params.numValues - nulls)
    else (0, 0)
  | .v1 .. => (0, 0)

def checkIndexBudget := V1.checkIndexBudgetWith indexCharge

def validate (limits : Limits) (data : List DataPage) : Except Leaf.Error Unit := do
  V1.checkSequence data
  checkIndexBudget limits.indexBudget data

/-- Bound all advertised expanded bodies, index streams and rows before
decoding the single entry- and byte-bounded dictionary. -/
def checkGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error CheckedChunk := do
  let framed ← frameGroup limits leafLimits selection index
  let expanded := (framed.frames.map (·.value.uncompressedSize)).sum
  if limits.maxExpandedChunkBytes < expanded then
    .error (.dictionaryExpandedChunkLimit limits.maxExpandedChunkBytes expanded)
  else
    Leaf.Dictionary.checkFramedUsing framed (planData selection.val) (validate limits)
      (V1.readEntries limits.toLimits leafLimits selection.val)

/-- Verify stored CRCs before the shared V2 preparation and reference or PLAIN decode. -/
def readGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error (Slots selection.val) :=
  Fallback.Snappy.readGroupUsing limits.dictionary leafLimits selection.val
    (checkGroup limits leafLimits selection index)

def readBound (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) : Events.ToIpc.Source :=
  Events.readBoundWith selection.val (readGroup limits leafLimits selection)

def readAll (snapshot : Snapshot.Limits) (limits : Limits) (leafLimits : Leaf.Limits) (input : Bytes)
    (ordinal : Nat) : Events.ToIpc.Source :=
  match openLeaf snapshot input ordinal with
  | .ok selection => readBound limits leafLimits selection
  | .error cause => .error (.openFailure cause)

def convert (limits : Limits) (inputLimits : Events.ToIpc.Limits)
    (outputLimits : Arrow.ObservationLimits) (input : Bytes) (ordinal : Nat) :
    Except Events.ToIpc.Error KBytes := do
  let selection ← openBound inputLimits input ordinal
  Events.ToIpc.emit outputLimits (readBound limits inputLimits.leaf selection)

/-- Original stored extent, raw level prefix and exact flag-selected suffix.
For a flat leaf the repetition span is empty. The suffix charge uses its
expanded byte count even if its physical bytes were literal. -/
structure BodyWire (bound : Bound) (frame : Parquet.Page.Frame) (limits : ScalarPage.Limits)
    (header : Parquet.Page.DataV2) (definitions : Bytes) (storedValues expandedValues : List UInt8) : Prop where
  slice : bound.snapshot.bytes.slice? frame.payload.start (some frame.payload.stop) =
    some (Leaf.Internal.body bound frame)
  storedSize : (Leaf.Internal.body bound frame).length = frame.value.compressedSize
  storedBound : frame.value.compressedSize ≤ limits.compressedBytes
  checksum : frame.value.crc = none ∨ ∃ crc, frame.value.crc = some crc ∧
    Compression.crc32Spec (Leaf.Internal.body bound frame).toList = crc
  expandedBound : frame.value.uncompressedSize ≤ limits.uncompressedBytes
  noRepetition : header.repetitionBytes = 0
  definitionSize : definitions.length = header.definitionBytes
  definitionBound : header.definitionBytes ≤ limits.levels.bytes
  definitionFits : header.definitionBytes ≤ frame.value.compressedSize ∧
    header.definitionBytes ≤ frame.value.uncompressedSize
  split : (Leaf.Internal.body bound frame).toList = definitions.toList ++ storedValues
  suffix : ScalarPage.ExactPayload (frame.value.compressedSize - header.definitionBytes)
    (frame.value.uncompressedSize - header.definitionBytes)
    (ScalarPage.v2Codec 7 (some header.isCompressed)) storedValues expandedValues

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2
