module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.FromIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Events.ToIpc.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Formats.Parquet.Reader.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip

open Silmaril.Formats Silmaril.Relational Parquet
open Parquet.RecursiveSchema.Tree.Mixed
open Parquet.RecursiveSchema.Tree.Mixed.RoundTrip
open Parquet.RecursiveSchema.Tree.Rows.Events (projectObservation)
open Arrow.RecursiveSchema (LogicalKind)
open Arrow.RecursiveSchema.Stream (Trace Completed TraceWire RecordWire)
open Arrow.RecursiveSchema.Stream.Events (signature declarations fieldName eraseBatch declarations_signature
  eraseBatches_ofTrace ofTrace projectTrace_id)
open Arrow.RecursiveSchema.Stream.Events.ToIpc (schemaOfFor schemaOfFor_exact selected_names)
open Writer.FromIpc (Selection SourceWire selected writerInput projectedBatches)

private theorem writer_input_id {ipc : Arrow.RecursiveSchema.Batch.Limits} {input : KBytes}
    {source : Trace LogicalKind} (wire : TraceWire ipc input source) (checksum : Bool) :
    writerInput source wire Scan.Projection.id checksum =
      ⟨source.schema, source.batches.map Completed.observed, checksum⟩ := by
  simp only [writerInput, Writer.FromIpc.projectedBatches, selected, projectTrace_id]
  change Writer.Input.mk (schemaOfFor (signature source.schema.fields)) ((ofTrace source wire).batches.map eraseBatch)
    checksum = _
  rw [schemaOfFor_exact (declarations_signature source.schema.fields), eraseBatches_ofTrace source wire]

private theorem written_events {limits : Writer.Limits} {input : Writer.Input} {out : Writer.Output}
    {opened : Source limits.schema.snapshot out.bytes} {groups : List Writer.WrittenGroup}
    (original : RecursiveSchema.Tree.Mixed.openFile limits.schema.snapshot out.bytes = .ok opened)
    (schema : RecursiveSchema.Tree.Writer.declaration Rows.Events.leafKind opened.schema = input.schema)
    (count : opened.snapshot.groupCount = input.groups.length)
    (checked : Writer.GroupsReadback limits opened.schema 0 input.groups groups) :
    ∃ events, Rows.Events.read limits.schema.snapshot limits.reader out.bytes = .ok events ∧
      declarations events.1 = input.schema.fields.map (fun field => (fieldName field, field)) ∧
      events.2.batches.map eraseBatch = input.groups ∧ events.2.termination = .eos := by
  have admitted : ∃ events, Rows.Events.readSource limits.reader opened.schema = .ok events := by
    unfold Rows.Events.readSource Parquet.Reader.Recursive.Groups.events
    rw [Parquet.Reader.readAll_opened]
    exact ⟨_, rfl⟩
  obtain ⟨events, accepted⟩ := admitted
  have observed := Rows.Events.readSource_wire accepted
  have groups := RecursiveSchema.Tree.Writer.GroupsReadbackFor.observations checked
  change (List.range' 0 input.groups.length).mapM (Rows.readGroup opened.schema limits.reader) =
    .ok input.groups at groups
  rw [← count, ← List.range_eq_range'] at groups
  have ⟨same, eos⟩ := observed.logical.completed.success groups
  have names := observed.logical.fieldsExact
  change declarations events.1 = (RecursiveSchema.Tree.Writer.declaration Rows.Events.leafKind opened.schema).fields.map _ at names
  rw [schema] at names
  exact ⟨events, by simpa [Rows.Events.read, original] using accepted, names, same, eos⟩

public theorem ipc_projected {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {output : Writer.Output} {selection : Selection}
    (imported : Writer.FromIpc.convert limits input checksum selection = .ok output)
    (exported : Rows.Events.ToIpc.convert limits.parquet.schema.snapshot limits.parquet.reader
      ipc output.bytes = .ok returned) :
    IpcWire limits ipc input returned checksum selection := by
  obtain ⟨source, original, _, _, construction, readback⟩ := (Writer.FromIpc.convert_readback imported).original
  obtain ⟨plan, _, _, planned, _⟩ := construction.original
  obtain ⟨opened, actual, _, schema, _, _, count, groups⟩ := readback.original
  obtain ⟨events, reopened, _, result⟩ := (Rows.Events.ToIpc.convert_readback exported).original
  rw [Rows.Events.readProjected_id] at reopened
  obtain ⟨observed, accepted, names, batches, _⟩ := written_events actual schema count groups
  have same : observed = events := Except.ok.inj (accepted.symm.trans reopened)
  subst observed
  rw [schemaOfFor_exact names, batches] at result
  exact ⟨source, original, plan, planned, result⟩

public theorem ipc_identity {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {output : Writer.Output}
    (imported : Writer.FromIpc.convert limits input checksum = .ok output)
    (exported : Rows.Events.ToIpc.convert limits.parquet.schema.snapshot limits.parquet.reader
      ipc output.bytes = .ok returned) :
    ∃ source, SourceWire limits.ipc input source ∧
      Arrow.RecursiveSchema.Stream.Writer.Readback ipc source.schema (source.batches.map Completed.observed) returned := by
  obtain ⟨source, wire, _, _, returned⟩ := (ipc_projected imported exported).original
  exact ⟨source, wire, by simpa only [writer_input_id] using returned⟩

public theorem ipc_batch_at {limits : Writer.FromIpc.Limits} {ipc : Arrow.RecursiveSchema.Batch.Limits}
    {input returned : KBytes} {checksum : Bool} {selection : Selection}
    (law : IpcWire limits ipc input returned checksum selection)
    {source : Trace LogicalKind} (opened : Arrow.RecursiveSchema.Stream.readFor LogicalKind limits.ipc input = .ok source)
    {index : Nat} {batch : Completed} (found : source.batches[index]? = some batch) :
    RecordWire limits.ipc source.schema input index batch.offset batch ∧
      ∃ (target : Trace LogicalKind) (targetBatch : Completed),
        SourceWire ipc returned target ∧ target.batches[index]? = some targetBatch ∧
        RecordWire ipc target.schema returned index targetBatch.offset targetBatch ∧
        targetBatch.observed = projectObservation (selected selection source) batch.observed := by
  obtain ⟨same, wire, _, _, result⟩ := law.original
  have equality : same = source := Except.ok.inj (wire.checked.symm.trans opened)
  subst same
  obtain ⟨target, _, strict, targetWire, _, batches, _, _, _⟩ := result.result
  have atIndex := congrArg (fun (xs : List Arrow.RecursiveSchema.Batch.Rows.Observation) => xs[index]?) batches
  change (target.batches.map Completed.observed)[index]? = (projectedBatches source wire.wire selection)[index]? at atIndex
  rw [Writer.FromIpc.projected_batches wire.wire selection, List.getElem?_map, List.getElem?_map, found] at atIndex
  cases position : target.batches[index]? with
  | none => simp [position] at atIndex
  | some targetBatch =>
    have rows : targetBatch.observed = projectObservation (selected selection source) batch.observed := by
      simpa [position, Function.comp_def] using atIndex
    exact ⟨by simpa only [Nat.zero_add] using wire.wire.chain.record_at found,
      target, targetBatch, ⟨strict, targetWire, Arrow.RecursiveSchema.Stream.readFor_eos strict⟩, position,
      by simpa only [Nat.zero_add] using targetWire.chain.record_at position, rows⟩

public theorem parquet_projected {schemaLimits : Snapshot.Limits} {rows : RecursiveSchema.Tree.Rows.Limits}
    {limits : Writer.FromIpc.Limits} {input : Bytes} {wire : KBytes} {checksum : Bool} {output : Writer.Output}
    {selection : Selection}
    (exported : Rows.Events.ToIpc.convert schemaLimits rows limits.ipc input selection = .ok wire)
    (imported : Writer.FromIpc.convert limits wire checksum = .ok output) :
    ParquetWire schemaLimits rows limits input wire selection output := by
  obtain ⟨events, _, completed, result⟩ := (Rows.Events.ToIpc.convert_readback exported).original
  obtain ⟨before, source, trace, openBefore, native, view, declared, batches, terminal⟩ := completed.selected.original
  have originalEos := terminal.symm.trans completed.terminal
  have names := selected_names (selection source) native.logical.fieldsExact declared
  obtain ⟨emitted, _, checkedIpc, _, arrowSchema, observations, _, _, _⟩ := result.result
  obtain ⟨admitted, ipcSource, _, _, construction, target⟩ := (Writer.FromIpc.convert_readback imported).original
  have identical : admitted = emitted := Except.ok.inj (ipcSource.checked.symm.trans checkedIpc)
  subst admitted
  rw [writer_input_id] at construction target
  obtain ⟨plan, _, _, planned, _⟩ := construction.original
  obtain ⟨after, openAfter, _, targetSchema, _, _, targetCount, targetGroups⟩ := target.original
  obtain ⟨returned, readReturned, returnedDecl, returnedObs, returnedEOS⟩ :=
    written_events openAfter targetSchema targetCount targetGroups
  have declaration : RecursiveSchema.Tree.Writer.declaration Rows.Events.leafKind after.schema = schemaOfFor (selection source).schema := by
    rw [targetSchema, arrowSchema, view]
  have originalCount : trace.batches.length = before.snapshot.groupCount := by
    simpa only [Rows.Events.sourceOf, List.length_map, List.length_range] using
      native.logical.completed.eos_length originalEos
  have emittedCount : emitted.batches.length = before.snapshot.groupCount := by
    simpa only [List.length_map, originalCount] using congrArg List.length (observations.trans batches)
  have groupCount : after.snapshot.groupCount = before.snapshot.groupCount := by
    simpa only [List.length_map, emittedCount] using targetCount
  refine ⟨before, source, trace, after, returned, emitted, plan, openBefore, native, originalEos, openAfter, declaration,
    ?_, readReturned, ?_, ?_, returnedEOS, groupCount, ipcSource, ?_⟩
  · simpa only [arrowSchema, view] using planned
  · rw [returnedDecl, arrowSchema, ← names, view]
  · rw [returnedObs, observations, view]
  · intro ordinal bound
    have all := native.groups
    have takeAll : (List.range before.snapshot.groupCount).take trace.batches.length =
        List.range before.snapshot.groupCount := List.take_of_length_le (by simp [originalCount])
    rw [takeAll] at all
    let sourceBatches := trace.batches.map eraseBatch
    have inside : ordinal < sourceBatches.length := by simpa [sourceBatches, originalCount] using bound
    obtain ⟨left, leftRead, leftRows⟩ : Rows.Events.CheckedRead rows before.schema ordinal sourceBatches[ordinal] := by
      simpa only [List.getElem_range, List.get_eq_getElem] using all.get (i := ordinal) (by simpa using bound) inside
    have recordBound : ordinal < emitted.batches.length := by rwa [emittedCount]
    let record := emitted.batches[ordinal]
    have found : emitted.batches[ordinal]? = some record := List.getElem?_eq_getElem recordBound
    have corresponding : (emitted.batches.map Completed.observed)[ordinal]? =
        some (projectObservation (selection source) left.observation) := by
      rw [observations, batches, List.getElem?_map]
      change (sourceBatches[ordinal]?).map _ = _
      rw [List.getElem?_eq_getElem inside, ← leftRows]
      rfl
    have equivalent : record.observed = projectObservation (selection source) left.observation := by
      simpa [List.getElem?_map, found] using corresponding
    obtain ⟨_, _, reopened⟩ := Writer.GroupsReadback.group_at targetGroups corresponding
    simp only [Nat.zero_add] at reopened
    obtain ⟨right, rightRead, rightRows, _⟩ := reopened
    exact ⟨left, record, right, leftRead, found, by simpa only [Nat.zero_add] using ipcSource.wire.chain.record_at found,
      rightRead, equivalent, rightRows.trans equivalent.symm⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.RoundTrip
