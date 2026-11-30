module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Conversion

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

open Arrow.RecursiveSchema hiding Limits
open Arrow.RecursiveSchema.Stream.Events (declarations)

public section

/-- Each visible Binary cell becomes a present BYTE_ARRAY with exactly
these octets, including the empty string. -/
theorem parquetValue_binary (octets : List UInt8) :
    parquetValue (.binary octets) = .leaf (.byteArray (Bytes.ofList octets)) := rfl

/-- Absent cells and the order of cells inside rows, Structs and LISTs
are preserved by the conversion. -/
theorem parquetCells_map (row : Binary.Rows.Row) :
    parquetCells row [] = row.map (Option.map parquetValue) := by
  simpa using Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.parquetCells_eq row []

theorem parquetObservation_count (batch : Binary.Rows.Observation) :
    (parquetObservation batch).rowCount = batch.rowCount := rfl

theorem convert_open_error {limits : Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {cause : Arrow.RecursiveSchema.Error}
    (refused : Binary.Stream.readTrace limits.ipc input = .error cause) :
    convert limits input checksum selection = .error (.openError (.schema cause)) := by
  simp [convert, refused]

/-- A reached source error takes precedence over every target budget and
retains the original cause and exact selected prefix. -/
theorem convert_source_error {limits : Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {events : SourceEvents} {cause : Binary.Stream.Error}
    (projected : Binary.Stream.Events.readProjected limits.ipc input selection = .ok events)
    (failed : events.2.termination = .readError cause) :
    convert limits input checksum selection =
      .error (.terminal cause (events.2.batches.map Binary.Stream.Events.eraseBatch)) := by
  simp [Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.convert_eq, projected, failed]

/-- Successful emission reopens as the admitted ordered IPC declaration
and one exact translated Parquet Events batch per projected IPC batch. -/
theorem convert_events {limits : Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {output : Writer.Output}
    (written : convert limits input checksum selection = .ok output) :
    ∃ source target, Binary.Stream.Events.readProjected limits.ipc input selection = .ok source ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection source ∧ source.2.termination = .eos ∧
      Rows.Events.read limits.parquet.tree.schema.snapshot limits.parquet.reader output.bytes = .ok target ∧
      declarations target.1 = declarations source.1 ∧
      target.2.batches.map (Writer.observation ∘ Rows.Events.eraseBatch) =
        source.2.batches.map (parquetObservation ∘ Binary.Stream.Events.eraseBatch) ∧
      target.2.termination = .eos :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.convert_events written

theorem convert_exact_eos {limits : Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {output : Writer.Output}
    (written : convert limits input checksum selection = .ok output) :
    ∃ offset, Arrow.EnvelopeWire limits.ipc.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len := by
  obtain ⟨_, _, _, wire, ended, _⟩ := convert_events written
  exact wire.eos ended

/-- A typed writer refusal always follows complete source admission. -/
theorem convert_writer_error {limits : Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {cause : Writer.Error}
    (refused : convert limits input checksum selection = .error (.writer cause)) :
    ∃ events, Binary.Stream.Events.readProjected limits.ipc input selection = .ok events ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection events ∧ events.2.termination = .eos ∧
      Writer.emit limits.parquet (writerInput events checksum) = .error cause :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.writer_result
    (result := .error cause) refused

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc
