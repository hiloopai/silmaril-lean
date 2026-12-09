module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Defs

/-! Bounded typed V5 BUFFER/ZSTD streams with append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta

structure Limits where
  zstd : Zstd.Limits := {}
  deltas : Nat := 4096
  deriving Repr

abbrev Error := Compressed.Delta.Error Zstd.Error
abbrev Termination := Compressed.Delta.Termination Zstd.Error
abbrev Trace := Compressed.Delta.Trace Zstd.Error

namespace Internal

abbrev ActiveState := Compressed.Delta.Internal.ActiveState BodyCompression.Stream.Budget

def codec (limits : Zstd.Limits) :
    Compressed.Delta.Codec Zstd.Internal.State BodyCompression.ExpandedBuffer
      Zstd.Error Zstd.Termination BodyCompression.Stream.Budget where
  profile := Zstd.Internal.profile limits
  initial := Zstd.Internal.initial limits
  physical := (·.physical)
  budget := (·.budget)
  resume := fun wire physical budget => ⟨wire, physical, budget⟩
  cursor_resume := fun _ _ _ => rfl

def settings (limits : Limits) :=
  Compressed.Delta.Limits.mk (codec limits.zstd) limits.zstd.typed limits.deltas

end Internal

/-- Read the completed base, append and record prefix at its original frame
boundaries, using the dictionary snapshot available at each record. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.Delta.read (Internal.settings limits) input

abbrev EventWire (limits : Zstd.Limits) :=
  Compressed.Delta.EventWire (Internal.codec limits) (Zstd.Internal.spec limits)

abbrev TailWire (limits : Zstd.Limits) :=
  Compressed.Delta.TailWire (Internal.codec limits) (Zstd.Internal.spec limits)

abbrev AfterBasesWire (limits : Limits) :=
  Compressed.Delta.AfterBasesWire (Internal.settings limits) (Zstd.Internal.spec limits.zstd)

abbrev TraceWire (limits : Limits) :=
  Compressed.Delta.TraceWire (Internal.settings limits) (Zstd.Internal.spec limits.zstd)

namespace Error

@[match_pattern] abbrev lifecycle := @Compressed.Delta.Error.lifecycle Zstd.Error
@[match_pattern] abbrev codec := @Compressed.Delta.Error.codec Zstd.Error

end Error

namespace Termination

@[match_pattern] abbrev eos := @Compressed.Delta.Termination.eos Zstd.Error
@[match_pattern] abbrev failed := @Compressed.Delta.Termination.failed Zstd.Error

end Termination

namespace Trace

@[match_pattern] abbrev mk := @Compressed.Delta.Trace.mk Zstd.Error
abbrev fields (trace : Trace) := Compressed.Delta.Trace.fields trace
abbrev bases (trace : Trace) := Compressed.Delta.Trace.bases trace
abbrev events (trace : Trace) := Compressed.Delta.Trace.events trace
abbrev termination (trace : Trace) := Compressed.Delta.Trace.termination trace

end Trace

namespace Internal

open Many.Internal (BasePass)
open Values.Delta.Internal (Active)

@[match_pattern] abbrev ActiveState.mk := @Compressed.Delta.Internal.ActiveState.mk BodyCompression.Stream.Budget
abbrev ActiveState.active {fields : List MixedValueField} (state : ActiveState fields) :=
  Compressed.Delta.Internal.ActiveState.active state
abbrev ActiveState.physical {fields : List MixedValueField} (state : ActiveState fields) :=
  Compressed.Delta.Internal.ActiveState.physical state
abbrev ActiveState.budget {fields : List MixedValueField} (state : ActiveState fields) :=
  Compressed.Delta.Internal.ActiveState.budget state

abbrev ActiveState.withCodec {fields : List MixedValueField} (active : Active fields) (state : Zstd.Internal.State) :=
  Compressed.Delta.Internal.ActiveState.withCodec (codec {}) active state

abbrev decoder {fields : List MixedValueField} :=
  @Compressed.Delta.Internal.decoder _ _ _ _ _ (codec {}) fields

abbrev commitAppend {fields : List MixedValueField} :=
  @Compressed.Delta.Internal.commitAppend _ _ _ _ _ (codec {}) fields

abbrev commitRecord {fields : List MixedValueField} :=
  @Compressed.Delta.Internal.commitRecord _ _ _ _ _ (codec {}) fields

abbrev appendStep (limits : Zstd.Limits) :=
  Compressed.Delta.Internal.appendStep (codec limits)

abbrev recordStep (limits : Zstd.Limits) :=
  Compressed.Delta.Internal.recordStep (codec limits)

abbrev step (limits : Zstd.Limits) :=
  Compressed.Delta.Internal.step (codec limits)

abbrev fail := @Compressed.Delta.Internal.fail Zstd.Error
abbrev finish := @Compressed.Delta.Internal.finish Zstd.Error

abbrev initialTail (limits : Limits) (pass : BasePass TypedColumn Zstd.Internal.State Zstd.Error)
    {fields : List MixedValueField} :=
  Compressed.Delta.Internal.initialTail (settings limits) pass (fields := fields)

abbrev afterBases (limits : Limits) :=
  Compressed.Delta.Internal.afterBases (settings limits)

end Internal

namespace EventWire

variable {limits : Zstd.Limits}

@[match_pattern] abbrev append := @Compressed.Delta.EventWire.append _ _ _ _ _ (Internal.codec limits)
  (Zstd.Internal.spec limits)
@[match_pattern] abbrev record := @Compressed.Delta.EventWire.record _ _ _ _ _ (Internal.codec limits)
  (Zstd.Internal.spec limits)

end EventWire

namespace TailWire

variable {limits : Zstd.Limits}

@[match_pattern] abbrev refused := @Compressed.Delta.TailWire.refused _ _ _ _ _ (Internal.codec limits)
  (Zstd.Internal.spec limits)
@[match_pattern] abbrev marker := @Compressed.Delta.TailWire.marker _ _ _ _ _ (Internal.codec limits)
  (Zstd.Internal.spec limits)
@[match_pattern] abbrev next := @Compressed.Delta.TailWire.next _ _ _ _ _ (Internal.codec limits)
  (Zstd.Internal.spec limits)

end TailWire

namespace TraceWire

variable {limits : Limits}

@[match_pattern] abbrev mk := @Compressed.Delta.TraceWire.mk _ _ _ _ _ (Internal.settings limits)
  (Zstd.Internal.spec limits.zstd)
abbrev wireBound {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Delta.TraceWire.wireBound wire
abbrev source {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Delta.TraceWire.source wire
abbrev distinct {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Delta.TraceWire.distinct wire
abbrev schema {input : KBytes} {trace : Trace} (wire : TraceWire limits input trace) :=
  Compressed.Delta.TraceWire.schema wire

end TraceWire

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Zstd.Delta
