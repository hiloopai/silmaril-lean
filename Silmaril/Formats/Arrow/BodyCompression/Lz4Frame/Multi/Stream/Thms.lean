module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Readback
import Silmaril.Formats.Arrow.MixedFlat.Events.Thms

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream

/-- Success identifies the exact original record, its bounded physical and
logical buffers, and the successor obtained by charging the whole record. -/
theorem readNext_sound {limits : Limits} {input : KBytes} {fields : List Field}
    {state next : State} {record : Record fields} (source : input.wf = true)
    (accepted : readNext limits input fields state = .ok (some (record, next))) :
    ∃ size, RecordWire limits input fields state size record ∧ next = state.advance size record :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readNext_sound source accepted

/-- Each logical event has the exact corresponding typed column slots and row count. -/
theorem Record.event_agrees {fields : List Field} (record : Record fields) :
    MixedFlat.Events.Agrees (schema fields) (observe fields record.metadata.batch.rowCount record.columns)
      record.event :=
  MixedFlat.Events.ofObserved_agrees _ _ record.ordered record.aligned

/-- Each completed prefix shares one original stream allowance. -/
theorem Prefix.bounds {limits : Limits} {input : KBytes} {fields : List Field}
    {state final : State} {records : List (Record fields)} (source : input.wf = true)
    (path : Prefix limits input fields state records final) :
    records.length ≤ state.remaining ∧ (totalRecords records).Within state.budget :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.prefix_bounds source path

/-- EOS is a complete modern marker at the end of the original carrier. -/
theorem readNext_eos {limits : Limits} {input : KBytes} {fields : List Field} {state : State} :
    readNext limits input fields state = .ok none ↔
      readEnvelope limits.observation.ipc input state.offset = .ok .eos ∧ state.offset + 8 = input.len :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readNext_eos

/-- The opened schema occupies the exact original metadata interval. -/
theorem admit_exact {limits : Limits} {input : KBytes} {fields : List Field} {start : Nat}
    (opened : Internal.admit limits input = .ok (fields, start)) :
    input.wf = true ∧ input.len ≤ limits.wireBytes ∧
    ∃ size, start = 8 + size ∧ EnvelopeWire limits.observation.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      BodyCompression.readSchema limits.observation.ipc (input.slice 8 size) = .ok fields :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.admit_exact opened

/-- The standard Events collector retains exactly the completed physical
record prefix, followed by exact EOS or its first refusal. -/
theorem readAll_exact {limits : Limits} {input : KBytes} {fields : List Field} {start : Nat}
    (opened : Internal.admit limits input = .ok (fields, start)) :
    ∃ records final stop,
      readAll limits input = .ok ⟨schema fields, ⟨records.map Record.event, stop⟩⟩ ∧
      Prefix limits input fields (State.initial limits start) records final ∧
      StopsAt limits input fields final stop :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.readAll_exact opened

theorem readNextLinked_eos {limits : Limits} {input : KBytes} {fields : List Field}
    {state : State} (frame : readEnvelope limits.observation.ipc input state.offset = .ok .eos)
    (exactEnding : state.offset + 8 = input.len) :
    readNextLinked limits input fields state = .ok none := by
  simp [readNextLinked, frame, exactEnding]

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream
