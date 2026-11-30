module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required.Defs

/-! Required modern TIMESTAMP in LZ4_RAW dictionary-backed Data Page V1 chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required

open Leaf.Dictionary (CheckedChunk DataPage FramedChunk)

structure Limits extends V1.Limits where
  indexBudget : Hybrid.Limits := ⟨1024 * 1024, 16 * 1024 * 1024⟩

abbrev Selection := Lz4Raw.Required.Selection
abbrev openLeaf := Lz4Raw.Required.openLeaf
abbrev openBound := Lz4Raw.Required.openBound

def frameGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error FramedChunk := do
  let bound := selection.val
  let chunk ← Leaf.Internal.selectChunkFor leafLimits bound (.lz4RawRequiredDictionary selection.property) index
  match Leaf.Dictionary.frameGroupFrom limits.dictionary leafLimits bound (.ok chunk) with
  | .error (.framing cause) =>
    .error (V1.locateFramingError leafLimits.framing bound.snapshot.bytes chunk.span cause)
  | other => other

/-- Both level widths must be zero and both V1 level tags must be RLE. The
entire expanded body is the value section for this schema. -/
def planData (bound : Bound) (frame : Parquet.Page.Frame) : Except DictionaryPageError DataPage := do
  let page ← V1.planData bound frame
  if page.params.schema ≠ ⟨0, 0⟩ then throw (.parameters .schemaLevels)
  match page.params.version with
  | .v1 3 3 => return page
  | _ => throw (.parameters (.scalar .unsupportedLevelEncoding))

/-- Required reference pages charge the entire expanded body and every
declared slot. PLAIN pages only use the expanded chunk budget. -/
def indexCharge (page : DataPage) : Nat × Nat :=
  if page.params.encoding = 8 then (page.params.sizes.uncompressed, page.params.numValues) else (0, 0)

def validate (limits : Limits) (data : List DataPage) : Except Leaf.Error Unit := do
  V1.checkSequence data
  V1.checkIndexBudgetWith indexCharge limits.indexBudget data

/-- Bound original stored and expanded bodies, declared rows, and expanded
indices before expanding the leading dictionary. -/
def checkGroupUsing (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat)
    (plan : Parquet.Page.Frame → Except DictionaryPageError DataPage) : Except Leaf.Error CheckedChunk := do
  let framed ← frameGroup limits leafLimits selection index
  let expanded := (framed.frames.map (·.value.uncompressedSize)).sum
  if limits.maxExpandedChunkBytes < expanded then
    .error (.dictionaryExpandedChunkLimit limits.maxExpandedChunkBytes expanded)
  else
    Leaf.Dictionary.checkFramedUsing framed plan (validate limits)
      (V1.readEntries limits.toLimits leafLimits selection.val)

def checkGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error CheckedChunk :=
  checkGroupUsing limits leafLimits selection index (planData selection.val)

/-- Verify original stored page CRCs, then resolve references or signed PLAIN words. -/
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

/-- Emit one batch per original group after the checked source reaches EOS. -/
def convert (limits : Limits) (inputLimits : Events.ToIpc.Limits) (outputLimits : Arrow.ObservationLimits)
    (input : Bytes) (ordinal : Nat) : Except Events.ToIpc.Error KBytes := do
  let selection ← openBound inputLimits input ordinal
  Events.ToIpc.emit outputLimits (readBound limits inputLimits.leaf selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required
