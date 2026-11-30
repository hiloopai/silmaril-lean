module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V1.Required.Defs

/-! Required modern TIMESTAMP in LZ4_RAW dictionary-backed Data Page V2 chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required

open Leaf.Dictionary (CheckedChunk DataPage)

abbrev Limits := V1.Required.Limits
abbrev Selection := V1.Required.Selection
abbrev openLeaf := V1.Required.openLeaf
abbrev openBound := V1.Required.openBound
abbrev frameGroup := V1.Required.frameGroup
abbrev indexCharge := V1.Required.indexCharge

/-- Retain the original V2 fields and require empty level spans, no nulls,
and exactly one value slot per row. Both resolved compression flags are admitted. -/
def planData (bound : Bound) (frame : Parquet.Page.Frame) : Except DictionaryPageError DataPage := do
  let page ← V2.planData bound frame
  if page.params.schema ≠ ⟨0, 0⟩ then throw (.parameters .schemaLevels)
  let .v2 nulls rows repetitions definitions _ := page.params.version |
    throw (.parameters .unsupportedPage)
  if nulls ≠ 0 then throw (.parameters (.scalar .invalidNullCount))
  if rows ≠ page.params.numValues then throw (.parameters (.scalar .invalidRowCount))
  if repetitions ≠ 0 then throw (.parameters (.scalar (.levels .unexpectedRepetitionSection)))
  if definitions ≠ 0 then throw (.parameters (.scalar (.levels .unexpectedDefinitionSection)))
  return page

/-- Charge all slots and the whole expanded body of a reference page, with
the same limits for literal and LZ4_RAW bodies. -/
def checkGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error CheckedChunk :=
  V1.Required.checkGroupUsing limits leafLimits selection index (planData selection.val)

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

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required
