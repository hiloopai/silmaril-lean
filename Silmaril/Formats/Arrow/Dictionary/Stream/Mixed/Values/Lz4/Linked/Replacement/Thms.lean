module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Replacement.Thms

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement

open Values.Replacement (Event Generations replay initial)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal (Cursor)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (forWidth)
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement.Internal (State)

theorem event_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {event : Event}
    (events : trace.events = earlier ++ event :: later) :
    ∃ (before after : Cursor (State trace.fields)),
      before.bindings.active.snapshot = replay (initial trace.fields trace.bases) earlier ∧
      EventWire limits (forWidth limits.lz4.typed trace.fields.length) input trace.advertised before event after :=
  Compressed.Replacement.event_at (profile := Internal.profile limits) wire events

theorem dictionary_stable {limits : Limits} {input other : KBytes} {first second : Trace}
    (before : TraceWire limits input first) (after : TraceWire limits other second)
    {earlier leftSuffix rightSuffix : List Event} {leftGen rightGen : Generations} {left right : Batch}
    (leftRecord : first.events = earlier ++ .record leftGen left :: leftSuffix)
    (rightRecord : second.events = earlier ++ .record rightGen right :: rightSuffix)
    (fields : first.fields = second.fields) (bases : first.bases = second.bases)
    {position : Nat} {field : Dictionary.Field} {kind : Arrow.FieldType} {index : DictionaryIndexType}
    {indices : List (Option Int)} {leftValues rightValues : TypedColumn}
    (fieldAt : first.fields[position]? = some (.dictionary field kind index))
    (leftColumn : left[position]? = some (.dictionary indices leftValues))
    (rightColumn : right[position]? = some (.dictionary indices rightValues)) :
    leftGen = rightGen ∧ leftValues = rightValues :=
  Compressed.Replacement.dictionary_stable (profile := Internal.profile limits)
    before after leftRecord rightRecord fields bases fieldAt leftColumn rightColumn

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Replacement
