module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Defs

/-! Bounded typed V5 BUFFER/LZ4_FRAME streams with append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta

structure Limits where
  lz4 : Lz4.Limits := {}
  deltas : Nat := 4096
  deriving Repr

abbrev Error := Compressed.Delta.Error Lz4.Error
abbrev Termination := Compressed.Delta.Termination Lz4.Error
abbrev Trace := Compressed.Delta.Trace Lz4.Error

namespace Internal

abbrev ActiveState := Compressed.Delta.Internal.ActiveState Nat

def codec (limits : Lz4.Limits) :
    Compressed.Delta.Codec Lz4.Internal.State BodyCompression.Lz4Frame.Expanded
      Lz4.Error Lz4.Termination Nat where
  profile := Lz4.Internal.profile limits
  initial := Lz4.Internal.initial limits
  physical := (·.physical)
  budget := (·.expanded)
  resume := fun wire physical budget => ⟨wire, physical, budget⟩
  cursor_resume := fun _ _ _ => rfl

def settings (limits : Limits) :=
  Compressed.Delta.Limits.mk (codec limits.lz4) limits.lz4.typed limits.deltas

end Internal

/-- Read the completed base, append and record prefix at its original frame
boundaries, using the dictionary snapshot available at each record. -/
def read (limits : Limits) (input : KBytes) : Except Many.OpenError Trace :=
  Compressed.Delta.read (Internal.settings limits) input

abbrev EventWire (limits : Lz4.Limits) :=
  Compressed.Delta.EventWire (Internal.codec limits) (Lz4.Internal.spec limits)

abbrev TailWire (limits : Lz4.Limits) :=
  Compressed.Delta.TailWire (Internal.codec limits) (Lz4.Internal.spec limits)

abbrev AfterBasesWire (limits : Limits) :=
  Compressed.Delta.AfterBasesWire (Internal.settings limits) (Lz4.Internal.spec limits.lz4)

abbrev TraceWire (limits : Limits) :=
  Compressed.Delta.TraceWire (Internal.settings limits) (Lz4.Internal.spec limits.lz4)

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta
