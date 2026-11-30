module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

open Silmaril.Formats
open Arrow.RecursiveSchema hiding Limits
open Arrow.RecursiveSchema.Stream.Events (declarations declarations_signature fieldName)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (selected_names)
open Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc

public theorem parquetCells_eq (row : Binary.Rows.Row) (reversed : Rows.Row) :
    parquetCells row reversed = reversed.reverse ++ row.map (Option.map parquetValue) := by
  induction row generalizing reversed with
  | nil => simp [parquetCells]
  | cons cell rest ih => cases cell <;> simp [parquetCells, ih, List.append_assoc]

public theorem writer_result {limits : Writer.FromIpc.Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection}
    {result : Except Parquet.RecursiveSchema.Tree.Physical.Writer.Error Writer.Output}
    (converted : convert limits input checksum selection = result.mapError Error.writer) :
    ∃ events, Binary.Stream.Events.readProjected limits.ipc input selection = .ok events ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection events ∧ events.2.termination = .eos ∧
      Writer.emit limits.parquet (writerInput events checksum) = result := by
  cases source : Binary.Stream.Events.readProjected limits.ipc input selection with
  | error cause => cases result <;> simp [convert, source, Except.mapError] at converted
  | ok events =>
    cases ending : events.2.termination with
    | eos =>
      refine ⟨events, rfl, Binary.Stream.Events.readProjected_wire source, ending, ?_⟩
      cases target : Writer.emit limits.parquet (writerInput events checksum) <;>
        cases result <;> simp_all [convert, Except.mapError]
    | _ => cases result <;> simp [convert, source, ending, Except.mapError] at converted

public theorem convert_events {limits : Writer.FromIpc.Limits} {input : KBytes} {checksum : Bool}
    {selection : Selection} {output : Writer.Output}
    (written : convert limits input checksum selection = .ok output) :
    ∃ source target, Binary.Stream.Events.readProjected limits.ipc input selection = .ok source ∧
      Binary.Stream.Events.ReadWire limits.ipc input selection source ∧ source.2.termination = .eos ∧
      Rows.Events.read limits.parquet.tree.schema.snapshot limits.parquet.reader output.bytes = .ok target ∧
      declarations target.1 = declarations source.1 ∧
      target.2.batches.map (Writer.observation ∘ Rows.Events.eraseBatch) =
        source.2.batches.map (parquetObservation ∘ Binary.Stream.Events.eraseBatch) ∧
      target.2.termination = .eos := by
  obtain ⟨source, accepted, wire, ended, emitted⟩ := writer_result (result := .ok output) written
  obtain ⟨_, _, reopened⟩ := Writer.emit_wire emitted
  obtain ⟨target, read, declared, batches, eos⟩ := reopened.events
  obtain ⟨original, _, _, selected, _, _⟩ := wire.original
  have names : declarations source.1 = (writerInput source checksum).schema.fields.map
      (fun field => (fieldName field, field)) := by
    rw [selected]
    exact selected_names (selection (Binary.Stream.Events.unprojected original))
      (declarations_signature original.schema.fields) rfl
  exact ⟨source, target, accepted, wire, ended, read, declared.trans names.symm, batches, eos⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.FromIpc
