module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Defs

/-! Bounded typed V5 streams with per-buffer Zstd and dictionary generation changes. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement

structure Limits where
  zstd : Zstd.Limits := {}
  updates : Nat := 4096
  decodedEntries : Nat := 1024 * 1024
  /-- Highest generation number per ID. Generation zero is the initial full base. -/
  generations : Nat := 4096
  deriving Repr

abbrev Error := Compressed.Replacement.Error Zstd.Error
abbrev Termination := Compressed.Replacement.Termination Zstd.Error
abbrev Trace := Compressed.Replacement.Trace Zstd.Error

namespace Internal

def lifecycle (limits : Limits) : Values.Replacement.Limits :=
  ⟨limits.zstd.typed, limits.updates, limits.decodedEntries, limits.generations⟩

def schema (limits : Limits) := BodyCompression.readMixedValueReplacementSchema limits.zstd.body.schemaNameBytes

abbrev profile (limits : Limits) :
    Compressed.Replacement.Profile Zstd.Internal.State BodyCompression.ExpandedBuffer Zstd.Error
      Zstd.Termination BodyCompression.Stream.Budget where
  codec := Zstd.Delta.Internal.codec limits.zstd
  lifecycle := lifecycle limits
  schema := schema limits
  streamError := fun
    | .typed (.stream cause) => some cause
    | _ => none

abbrev State := Compressed.Replacement.Internal.State BodyCompression.Stream.Budget

-- Keep the original ZSTD cursor operations at their specialized types.
variable {fields : List MixedValueField}

@[match_pattern] abbrev State.mk := @Compressed.Replacement.Internal.State.mk BodyCompression.Stream.Budget
abbrev State.active (state : State fields) := Compressed.Replacement.Internal.State.active state
abbrev State.physical (state : State fields) := Compressed.Replacement.Internal.State.physical state
abbrev State.budget (state : State fields) := Compressed.Replacement.Internal.State.budget state
abbrev State.withCodec := @Compressed.Replacement.Internal.State.withCodec _ _ _ _ _
  (Zstd.Delta.Internal.codec {}) fields
abbrev decoder := @Compressed.Replacement.Internal.decoder _ _ _ _ _ (Zstd.Delta.Internal.codec {}) fields
abbrev commitUpdate := @Compressed.Replacement.Internal.commitUpdate _ _ _ _ _
  (Zstd.Delta.Internal.codec {}) fields
abbrev commitRecord := @Compressed.Replacement.Internal.commitRecord _ _ _ _ _
  (Zstd.Delta.Internal.codec {}) fields
abbrev updateStep (limits : Limits) := Compressed.Replacement.Internal.updateStep (profile limits)
abbrev recordStep (limits : Limits) := Compressed.Replacement.Internal.recordStep (profile limits)
abbrev step (limits : Limits) := Compressed.Replacement.Internal.step (profile limits)
abbrev fail := @Compressed.Replacement.Internal.fail Zstd.Error
abbrev finish := @Compressed.Replacement.Internal.finish Zstd.Error
abbrev initialTail (limits : Limits) := @Compressed.Replacement.Internal.initialTail _ _ _ _ _ (profile limits)
abbrev baseFailure (limits : Limits) := Compressed.Replacement.Internal.baseFailure (profile limits)
abbrev afterBases (limits : Limits) := Compressed.Replacement.Internal.afterBases (profile limits)

end Internal

/-- Load all full bases, then use the active generation at each record.
Full updates require DICTIONARY_REPLACEMENT. Appends can be interleaved. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.Replacement.read (Internal.profile limits) input

abbrev EventWire (limits : Limits) :=
  Compressed.Replacement.EventWire (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
abbrev TailWire (limits : Limits) :=
  Compressed.Replacement.TailWire (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
abbrev EndAt (limits : Limits) := Compressed.Replacement.EndAt (Internal.profile limits)
abbrev AfterBasesWire (limits : Limits) :=
  Compressed.Replacement.AfterBasesWire (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
abbrev TraceWire (limits : Limits) :=
  Compressed.Replacement.TraceWire (Internal.profile limits) (Zstd.Internal.spec limits.zstd)

namespace Error

@[match_pattern] abbrev lifecycle := @Compressed.Replacement.Error.lifecycle Zstd.Error
@[match_pattern] abbrev mixed := @Compressed.Replacement.Error.mixed Zstd.Error
@[match_pattern] abbrev codec := @Compressed.Replacement.Error.codec Zstd.Error

end Error

namespace Termination

@[match_pattern] abbrev eos := @Compressed.Replacement.Termination.eos Zstd.Error
@[match_pattern] abbrev failed := @Compressed.Replacement.Termination.failed Zstd.Error

end Termination

namespace Trace

@[match_pattern] abbrev mk := @Compressed.Replacement.Trace.mk Zstd.Error
abbrev advertised (trace : Trace) := Compressed.Replacement.Trace.advertised trace
abbrev compressedBody (trace : Trace) := Compressed.Replacement.Trace.compressedBody trace
abbrev fields (trace : Trace) := Compressed.Replacement.Trace.fields trace
abbrev bases (trace : Trace) := Compressed.Replacement.Trace.bases trace
abbrev events (trace : Trace) := Compressed.Replacement.Trace.events trace
abbrev termination (trace : Trace) := Compressed.Replacement.Trace.termination trace

end Trace

namespace EventWire

variable {limits : Limits}

@[match_pattern] abbrev dictionary := @Compressed.Replacement.EventWire.dictionary _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
@[match_pattern] abbrev record := @Compressed.Replacement.EventWire.record _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)

end EventWire

namespace TailWire

variable {limits : Limits}

@[match_pattern] abbrev refused := @Compressed.Replacement.TailWire.refused _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
@[match_pattern] abbrev marker := @Compressed.Replacement.TailWire.marker _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
@[match_pattern] abbrev next := @Compressed.Replacement.TailWire.next _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)

end TailWire

namespace TraceWire

variable {limits : Limits}

@[match_pattern] abbrev mk := @Compressed.Replacement.TraceWire.mk _ _ _ _ _
  (Internal.profile limits) (Zstd.Internal.spec limits.zstd)
abbrev wireBound {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Replacement.TraceWire.wireBound wire
abbrev source {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Replacement.TraceWire.source wire
abbrev distinct {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Replacement.TraceWire.distinct wire
abbrev schema {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Replacement.TraceWire.schema wire

end TraceWire

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Replacement
