module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement

/-- The accepted frames are contiguous, with checked active generations
and exact budget transitions through the first refusal or EOS. -/
theorem read_wire {limits : Limits} {input : KBytes} {trace : Trace}
    (success : read limits input = .ok trace) : TraceWire limits input trace :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.read_wire success

theorem TraceWire.reference {limits : Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    ReferencePrefix trace.fields (baseSnapshot trace.bases) trace.events :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.trace_reference wire

/-- Updating one active generation preserves every other ID. -/
theorem update_other {snapshot : Dictionaries} {id query : Int} (different : query ≠ id)
    (update : Update) (entries : DictionaryValues) :
    updateAt snapshot id update entries query = snapshot query :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.update_other different update entries

/-- A record's generations and indexed values are evaluated after its
preceding prefix of events. -/
theorem ReferencePrefix.record_snapshot {fields : List Field} {snapshot : Dictionaries}
    {earlier later : List Event} {generations : List Nat} {batch : Many.Batch}
    (observed : ReferencePrefix fields snapshot (earlier ++ .record generations batch :: later)) :
    RecordAt (replay snapshot earlier) fields generations batch :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.record_snapshot observed

/-- At a fixed position and same original indices, replacing later
dictionaries preserves the earlier typed batch and observed generations. -/
theorem ReferencePrefix.record_stable {fields : List Field} {snapshot : Dictionaries}
    {earlier suffix extended : List Event} {firstGen laterGen : List Nat} {first later : Many.Batch}
    (one : ReferencePrefix fields snapshot (earlier ++ .record firstGen first :: suffix))
    (two : ReferencePrefix fields snapshot (earlier ++ .record laterGen later :: extended))
    (same : first.map (·.indices) = later.map (·.indices)) :
    firstGen = laterGen ∧ first = later :=
  Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement.record_stable one two same

end Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement
