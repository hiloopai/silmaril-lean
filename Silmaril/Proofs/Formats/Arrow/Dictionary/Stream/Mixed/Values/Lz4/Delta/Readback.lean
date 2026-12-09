module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Compressed.Delta.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta

open Silmaril.Formats.Arrow hiding Error Limits
open Silmaril.Formats.Arrow.Dictionary
open Stream.Mixed.Values (TypedColumn baseField)
open Stream.Mixed.Values.Delta (Event replay)
open Stream.Mixed.Values.Lz4.Delta
open Stream.Many.Internal (forWidth)
open Stream.Mixed.Values.Lz4 (BodyWire)
open BodyCompression.Lz4Frame (Expanded)

theorem append_at {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) {earlier later : List Event} {id : Int} {values : TypedColumn}
    (events : trace.events = earlier ++ .append id values :: later) :
    ∃ (state : Stream.Mixed.Values.Lz4.Internal.State) (size work : Nat) (message : BatchMessage)
        (logical : List Expanded) (current : Column),
      (replay trace.bases earlier).lookup id = some ⟨values.kind, current⟩ ∧
      Stream.MessageWireUsing readLz4BatchMessage (forWidth limits.lz4.typed trace.fields.length)
        input state.cursor.offset size message ∧ message.kind = .dictionary id true ∧
      BodyWire limits.lz4 input [baseField values.kind] state work size message logical ∧
      Stream.Mixed.Values.Lz4.BaseColumnWire values.kind message.metadata.nodes logical values.cells := by
  obtain ⟨before, _, snapshot, linked⟩ := Stream.Mixed.Values.Compressed.Delta.event_at wire events
  cases linked with
  | append plan frame kind same original body _ _ =>
    let state := Stream.Mixed.Values.Compressed.Delta.Internal.decoder
      (Stream.Mixed.Values.Lz4.Delta.Internal.codec limits.lz4) before
    refine ⟨state, _, plan.work, _, _, plan.slot.val.cells.toList, ?_, frame, kind, ?_, original⟩
    · rw [← snapshot, same]
      exact plan.slot.property
    · exact same.symm ▸ body

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Delta
