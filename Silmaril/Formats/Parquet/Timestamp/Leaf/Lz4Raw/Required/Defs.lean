module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.ScalarDispatch.Defs

/-! Opt-in required modern TIMESTAMP with PLAIN V1/V2 pages and LZ4_RAW chunks. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required

abbrev Selection := { bound : Leaf.Bound // bound.ModernRequired }

/-- Select the original modern annotation and require a flat required leaf. -/
def openLeaf (limits : Snapshot.Limits) (input : Bytes) (ordinal : Nat) :
    Except Leaf.Error Selection :=
  match opened : Leaf.openLeaf limits input ordinal with
  | .error cause => .error cause
  | .ok bound =>
    if required : bound.binding.leaf.repetition = some .required then
      .ok ⟨bound, required, limits, input, ordinal, opened⟩
    else .error .schemaLevels

def readGroup (limits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error (Leaf.Slots selection.val) :=
  ScalarDispatch.readGroupWith {} limits selection.val (.lz4RawRequiredPlain selection.property) index

def readBound (limits : Leaf.Limits) (selection : Selection) : Events.ToIpc.Source :=
  Events.readBoundWith selection.val (readGroup limits selection)

/-- Preserve the complete earlier groups when a reached group fails. -/
def readAll (snapshot : Snapshot.Limits) (limits : Leaf.Limits) (input : Bytes) (ordinal : Nat) :
    Events.ToIpc.Source :=
  match openLeaf snapshot input ordinal with
  | .ok selection => readBound limits selection
  | .error cause => .error (.openFailure cause)

def openBound (limits : Events.ToIpc.Limits) (input : Bytes) (ordinal : Nat) :
    Except Events.ToIpc.Error Selection :=
  Events.ToIpc.openSelectionUsing limits input
    (fun bytes => openLeaf limits.snapshot bytes ordinal) Subtype.val

/-- Emit one IPC batch per original group after the checked source reaches EOS. -/
def convert (inputLimits : Events.ToIpc.Limits) (outputLimits : Arrow.ObservationLimits)
    (input : Bytes) (ordinal : Nat) : Except Events.ToIpc.Error KBytes := do
  let selection ← openBound inputLimits input ordinal
  Events.ToIpc.emit outputLimits (readBound inputLimits.leaf selection)

end Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Required
