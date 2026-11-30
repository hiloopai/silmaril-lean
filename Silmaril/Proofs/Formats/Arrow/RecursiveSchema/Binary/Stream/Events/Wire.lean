module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.Defs
import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.Thms
import Silmaril.Formats.Arrow.RecursiveSchema.Stream.Thms

@[expose] public section

namespace Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events

open Silmaril.Relational
open Silmaril.Formats.Arrow.RecursiveSchema.Binary
open Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events
open Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events
  (ofBatchWith eraseBatchWith_ofBatchWith eraseBatchWith_projectColumns terminal projectTrace projectObservation)

theorem batch_map {limits : Stream.Limits} {input : KBytes} (source : Stream.Trace)
    (wire : Stream.TraceWire limits input source) (selection : Scan.Projection (unprojected source)) :
    (projectTrace selection (ofTrace source wire)).batches.map eraseBatch =
      source.batches.map (fun record => projectObservation selection record.observed) := by
  simp only [projectTrace, ofTrace]
  rw [List.map_map, List.map_map]
  rw [← List.attach_map_val (l := source.batches)]
  apply List.map_congr_left
  intro record _
  obtain ⟨frame, observed, opened, decoded, checked, eq⟩ := wire.chain.record_of_mem record.property
  have fit : ∀ row ∈ record.val.observed.rows, Rows.RowFits source.schema.fields row := by
    rw [eq]
    exact checked.typed
  have count : record.val.observed.rows.length = record.val.observed.rowCount := by
    rw [eq]
    exact checked.count
  change eraseBatch (selection.projectColumns (ofBatchWith source.schema.fields record.val.observed fit)) =
    projectObservation selection record.val.observed
  unfold eraseBatch
  rw [eraseBatchWith_projectColumns, eraseBatchWith_ofBatchWith _ _ fit count]

theorem projected {limits : Stream.Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (accepted : readProjected limits input selection = .ok events) :
    ReadWire limits input selection events := by
  unfold readProjected Silmaril.Formats.Arrow.RecursiveSchema.Stream.Events.project Silmaril.Formats.Arrow.RecursiveSchema.Binary.Stream.Events.read at accepted
  split at accepted
  · contradiction
  · rename_i source opened
    have wire := Stream.readTrace_wire opened
    simp only [Except.map] at accepted
    cases Except.ok.inj accepted
    exact ⟨source, wire, opened, rfl, batch_map source wire _, rfl⟩

theorem batch_at {limits : Stream.Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (checked : ReadWire limits input selection events)
    {index : Nat} {event : Formats.Arrow.Events.Batch events.1 ValueFor}
    (found : events.2.batches[index]? = some event) :
    ∃ source record, Stream.readTrace limits input = .ok source ∧
      Stream.RecordWire limits source.schema input index record.offset record ∧
      eraseBatch event = projectObservation (selection (unprojected source)) record.observed := by
  obtain ⟨source, wire, opened, _, batches, _⟩ := checked.original
  have aligned := congrArg (fun values : List Rows.Observation => values[index]?) batches
  rw [List.getElem?_map, List.getElem?_map, found] at aligned
  cases available : source.batches[index]? with
  | none => simp [available] at aligned
  | some record =>
    exact ⟨source, record, opened, by simpa using wire.chain.record_at available,
      by simpa [available] using aligned⟩

theorem failure {limits : Stream.Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source} {ordinal offset : Nat} {cause : Stream.Cause}
    (checked : ReadWire limits input selection events)
    (failed : events.2.termination = .readError (.failed ordinal offset cause)) :
    ordinal = events.2.batches.length ∧
      ∃ source unspent, Stream.readTrace limits input = .ok source ∧
        source.terminal = .failed ordinal offset cause ∧
        offset = source.batches.foldl (fun _ record => record.next) source.schemaEnd ∧
        unspent + ordinal = limits.schema.ipc.batches ∧
        Stream.FailureWire limits source.schema input offset unspent cause := by
  obtain ⟨source, wire, opened, _, observations, ending⟩ := checked.original
  have reached : source.terminal = .failed ordinal offset cause := by
    rw [failed] at ending
    cases h : source.terminal <;> simpa [h, terminal] using ending.symm
  obtain ⟨count, unspent, budget, original⟩ := Stream.readTrace_failure opened reached
  have lengths := congrArg List.length observations
  have endOffset := wire.chain.end_offset
  rw [reached] at endOffset
  simp only [List.length_map] at lengths
  exact ⟨count.trans lengths.symm, source, unspent, opened, reached, endOffset, budget, original⟩

theorem eos {limits : Stream.Limits} {input : KBytes}
    {selection : (source : Signature) → Scan.Projection source}
    {events : Σ source : Signature, Trace source}
    (checked : ReadWire limits input selection events)
    (ended : events.2.termination = .eos) :
    ∃ offset, Formats.Arrow.EnvelopeWire limits.schema.ipc input.toList offset .eos ∧ offset + 8 = input.len := by
  obtain ⟨source, _, opened, _, _, ending⟩ := checked.original
  rw [ended] at ending
  cases h : source.terminal with
  | failed => simp [h, terminal] at ending
  | eos ordinal offset =>
    obtain ⟨_, wire, exactEnd⟩ := Stream.readTrace_eos opened h
    exact ⟨offset, wire, exactEnd⟩

end Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Binary.Stream.Events
