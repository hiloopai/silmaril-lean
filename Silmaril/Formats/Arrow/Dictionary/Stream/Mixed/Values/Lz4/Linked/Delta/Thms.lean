module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta

open Values.Delta (Event replay)
open Many.Internal (forWidth)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta.Internal (ActiveState)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal (Cursor)

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (ActiveState trace.fields)),
      before.bindings.active.bases = replay trace.bases earlier ∧
      EventWire limits.lz4 (forWidth limits.lz4.typed trace.fields.length) input before event after :=
  Compressed.Delta.event_at wire events

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Delta
