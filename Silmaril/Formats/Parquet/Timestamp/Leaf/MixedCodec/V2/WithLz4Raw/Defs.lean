module

public import Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithUncompressed.Defs
public import Silmaril.Formats.Parquet.Timestamp.Leaf.Lz4Raw.Dictionary.V2.Required.Defs

/-! Opt-in LZ4_RAW V2 dictionary groups in the checked mixed-codec TIMESTAMP reader. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw

structure Limits where
  base : WithUncompressed.Limits := {}
  optionalLz4Raw : Lz4Raw.Dictionary.V2.Limits := {}
  requiredLz4Raw : Lz4Raw.Dictionary.V2.Required.Limits := {}

/-- Keep evidence that this exact bound leaf has its modern footer annotation. -/
abbrev Selection := { bound : Bound // ∃ (limits : Snapshot.Limits) (input : Bytes) (ordinal : Nat),
  Leaf.openLeaf limits input ordinal = .ok bound }

inductive GroupError where
  | selection (cause : Leaf.Error)
  | base (cause : WithUncompressed.GroupError)
  | lz4Raw (cause : Leaf.Error)
  deriving DecidableEq, Repr

inductive SourceError where
  | groupFailure (index : Nat) (cause : GroupError)
  deriving DecidableEq, Repr

inductive Error where
  | openFailure (cause : Events.ToIpc.Error)
  | source (cause : SourceError)
  | closed
  | writer (cause : Arrow.TimestampStream.Writer.Error)
  deriving DecidableEq, Repr

def openLeaf (limits : Snapshot.Limits) (input : Bytes) (ordinal : Nat) : Except Leaf.Error Selection :=
  match checked : Leaf.openLeaf limits input ordinal with
  | .error cause => .error cause
  | .ok bound => .ok ⟨bound, limits, input, ordinal, checked⟩

def openBound (limits : Events.ToIpc.Limits) (input : Bytes) (ordinal : Nat) :
    Except Events.ToIpc.Error Selection :=
  Events.ToIpc.openSelectionUsing limits input (fun bytes => openLeaf limits.snapshot bytes ordinal) Subtype.val

/-- Select the strict V2 dictionary reader for the original leaf repetition. -/
def readLz4RawGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except Leaf.Error (Slots selection.val) :=
  let bound := selection.val
  if optional : bound.binding.leaf.repetition = some .optional then
    Lz4Raw.Dictionary.V2.readGroup limits.optionalLz4Raw leafLimits ⟨bound, optional, selection.property⟩ index
  else if required : bound.binding.leaf.repetition = some .required then
    Lz4Raw.Dictionary.V2.Required.readGroup limits.requiredLz4Raw leafLimits ⟨bound, required, selection.property⟩ index
  else .error .schemaLevels

/-- Dispatch using the codec of the original selected chunk in this group.
Codec 7 uses the dictionary profile with optional terminal PLAIN fallback. -/
def readGroup (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) (index : Nat) :
    Except GroupError (Slots selection.val) := do
  let codec ← (V2.selectedCodec selection.val index).mapError .selection
  if codec = Payload.Codec.lz4Raw.id then
    (readLz4RawGroup limits leafLimits selection index).mapError .lz4Raw
  else
    (WithUncompressed.readGroup limits.base leafLimits selection.val index).mapError .base

def trace (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection) :
    Arrow.Events.Trace (Events.schema selection.val) Events.Cell SourceError :=
  V2.traceUsing selection.val (readGroup limits leafLimits selection) .groupFailure

def convert (limits : Limits) (inputLimits : Events.ToIpc.Limits) (output : Arrow.ObservationLimits)
    (input : Bytes) (ordinal : Nat) : Except Error KBytes := do
  let selection ← (openBound inputLimits input ordinal).mapError .openFailure
  V2.emitUsing output selection.val (trace limits inputLimits.leaf selection) .source .closed .writer

/-- A successful route keeps the original codec and the strict dispatcher's
result on the same selected leaf. -/
inductive GroupWire (limits : Limits) (leafLimits : Leaf.Limits) (selection : Selection)
    (index : Nat) (slots : Slots selection.val) : Prop where
  | base {codec : Int} (selected : V2.selectedCodec selection.val index = .ok codec)
      (other : codec ≠ Payload.Codec.lz4Raw.id)
      (wire : WithUncompressed.GroupWire limits.base leafLimits selection.val index slots)
  | optionalLz4Raw (selected : V2.selectedCodec selection.val index = .ok Payload.Codec.lz4Raw.id)
      (optional : selection.val.ModernOptional)
      (wire : Lz4Raw.Dictionary.V2.readGroup limits.optionalLz4Raw leafLimits ⟨selection.val, optional⟩ index = .ok slots)
  | requiredLz4Raw (selected : V2.selectedCodec selection.val index = .ok Payload.Codec.lz4Raw.id)
      (required : selection.val.ModernRequired)
      (wire : Lz4Raw.Dictionary.V2.Required.readGroup limits.requiredLz4Raw leafLimits
        ⟨selection.val, required⟩ index = .ok slots)

end Silmaril.Formats.Parquet.Timestamp.Leaf.MixedCodec.V2.WithLz4Raw
