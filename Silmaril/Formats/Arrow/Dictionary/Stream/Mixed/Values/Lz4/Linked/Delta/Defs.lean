module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Defs

/-! Bounded typed V5 BUFFER/LZ4_FRAME streams with append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta

structure Limits where
  lz4 : Lz4.Linked.Limits := {}
  deltas : Nat := 4096
  deriving Repr

abbrev Error := Compressed.Delta.Error Lz4.Linked.Error
abbrev Termination := Compressed.Delta.Termination Lz4.Linked.Error
abbrev Trace := Compressed.Delta.Trace Lz4.Linked.Error

namespace Internal

abbrev ActiveState := Compressed.Delta.Internal.ActiveState (Nat × BodyCompression.Lz4Frame.Multi.Quota)

def codec (limits : Lz4.Linked.Limits) :
    Compressed.Delta.Codec Lz4.Linked.Internal.State BodyCompression.Lz4Frame.Multi.Expanded
      Lz4.Linked.Error Lz4.Linked.Termination (Nat × BodyCompression.Lz4Frame.Multi.Quota) where
  profile := Lz4.Linked.Internal.profile limits
  initial := Lz4.Linked.Internal.initial limits
  physical := (·.physical)
  budget := fun state => (state.expanded, state.quota)
  resume := fun wire physical budget => ⟨wire, physical, budget.1, budget.2⟩
  cursor_resume := fun _ _ _ => rfl

def settings (limits : Limits) :=
  Compressed.Delta.Limits.mk (codec limits.lz4) limits.lz4.typed limits.deltas

end Internal

/-- Read the completed base, append and record prefix at its original frame
boundaries, using the dictionary snapshot available at each record. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.Delta.read (Internal.settings limits) input

abbrev EventWire (limits : Lz4.Linked.Limits) :=
  Compressed.Delta.EventWire (Internal.codec limits) (Lz4.Linked.Internal.spec limits)

abbrev TailWire (limits : Lz4.Linked.Limits) :=
  Compressed.Delta.TailWire (Internal.codec limits) (Lz4.Linked.Internal.spec limits)

abbrev AfterBasesWire (limits : Limits) :=
  Compressed.Delta.AfterBasesWire (Internal.settings limits) (Lz4.Linked.Internal.spec limits.lz4)

abbrev TraceWire (limits : Limits) :=
  Compressed.Delta.TraceWire (Internal.settings limits) (Lz4.Linked.Internal.spec limits.lz4)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta
