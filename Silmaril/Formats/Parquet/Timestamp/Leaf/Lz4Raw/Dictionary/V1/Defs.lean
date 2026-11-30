module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Fallback.Snappy.Defs

/-! Nullable modern TIMESTAMP in LZ4_RAW dictionary-backed Data Page V1 chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1

open Leaf.Dictionary (CheckedChunk DataPage)

structure Limits where
  dictionary : Leaf.Dictionary.Limits := {}
  maxExpandedChunkBytes : Nat := 64 * 1024 * 1024

abbrev Selection := Lz4Raw.Selection

abbrev openLeaf := Lz4Raw.openLeaf

/-- Keep one original PLAIN dictionary and the original ordered frame list. -/
def frameGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :=
  Leaf.Dictionary.frameGroupFrom limits.dictionary leafLimits selection.val
    (Leaf.Internal.selectChunkFor leafLimits selection.val (.lz4RawDictionary selection.property) index)

def planData (bound : Bound) (frame : Parquet.Page.Frame) : Except DictionaryPageError DataPage :=
  match frame.value.kind with
  | .dictionary _ => .error .misplacedDictionary
  | .dataV1 header =>
    if Fallback.admits header.encoding then
      ((Timestamp.Page.parameters bound.binding.leaf bound.levels 7 frame.value).mapError .parameters).map
        (fun params => ⟨frame, params⟩)
    else .error (.encoding header.encoding)
  | _ => .error (.parameters .unsupportedPage)

/-- Permit a dictionary-only chunk or one irreversible switch to PLAIN. -/
def checkSequence (data : List DataPage) : Except Leaf.Error Unit :=
  if data.any (fun page => page.params.encoding == 0) then Fallback.checkSequence data else .ok ()

def readEntries (limits : Limits) (leafLimits : Leaf.Limits) (bound : Bound) :=
  Leaf.Dictionary.Snappy.readEntriesWithCodec .lz4Raw .plain limits.dictionary leafLimits bound

/-- Sum the advertised expanded dictionary and every data body before
expanding any frame, then check header order and the complete slot count. -/
def checkGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error CheckedChunk := do
  let framed ← frameGroup limits leafLimits selection index
  let expanded := (framed.frames.map (·.value.uncompressedSize)).sum
  if limits.maxExpandedChunkBytes < expanded then
    .error (.dictionaryExpandedChunkLimit limits.maxExpandedChunkBytes expanded)
  else
    Leaf.Dictionary.checkFramedUsing framed (planData selection.val) checkSequence
      (readEntries limits leafLimits selection.val)

/-- Resolve chunk-local references and PLAIN fallback using the original stored CRCs. -/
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

def openBound (limits : Events.ToIpc.Limits) (input : Bytes) (ordinal : Nat) :
    Except Events.ToIpc.Error Selection :=
  Events.ToIpc.openSelectionUsing limits input (fun bytes => openLeaf limits.snapshot bytes ordinal) Subtype.val

/-- Emit IPC only after complete source EOS, with one batch per original group. -/
def convert (limits : Limits) (inputLimits : Events.ToIpc.Limits)
    (outputLimits : Arrow.ObservationLimits) (input : Bytes) (ordinal : Nat) :
    Except Events.ToIpc.Error KBytes := do
  let selection ← openBound inputLimits input ordinal
  Events.ToIpc.emit outputLimits (readBound limits inputLimits.leaf selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1
