module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Defs
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream
open Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream.Internal

private theorem bind_ok {ε α β : Type} {input : Except ε α} {next : α → Except ε β} {out : β}
    (success : (input >>= next) = .ok out) : ∃ value, input = .ok value ∧ next value = .ok out := by
  cases input with
  | error => contradiction
  | ok value => exact ⟨value, rfl, success⟩

private theorem mapError_ok {ε δ α : Type} {input : Except ε α} {wrap : ε → δ} {out : α}
    (success : input.mapError wrap = .ok out) : input = .ok out := by
  cases input <;> cases success
  rfl

private theorem decodeColumns_sound {fields : List Field} {metadata : BodyCompression.Metadata}
    {buffers : List Expanded} {length : Nat} {layout : metadata.batch.Fits fields length}
    {record : Record fields} (success : decodeColumns metadata fields buffers layout = .ok record) :
    record.metadata = metadata ∧ record.buffers = buffers ∧
    BodyCompression.ColumnsWireUsing Expanded.bytes fields metadata.batch.nodes buffers record.columns := by
  unfold decodeColumns at success
  split at success
  · contradiction
  · rename_i columns decoded
    cases success
    exact ⟨rfl, rfl, BodyCompression.Internal.readColumnsUsing_sound decoded⟩

private theorem budget_rows {limits : ObservationLimits} {fields rows : Nat}
    (success : Body.checkBudget limits fields rows = .ok ()) :
    rows ≤ limits.totalRows ∧ fields * rows ≤ limits.totalCells := by
  unfold Body.checkBudget at success
  split at success
  · contradiction
  rename_i rows
  split at success
  · contradiction
  rename_i cells
  exact ⟨Nat.le_of_not_gt rows, Nat.le_of_not_gt cells⟩

private theorem record_sound {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits}
    {input : KBytes} {fields : List Field} {state : State} {size : Nat} {record : Record fields}
    (source : input.wf = true)
    (envelope : readEnvelope limits.observation.ipc input state.offset = .ok (.metadata size))
    (success : readRecord limits input fields state size = .ok record) :
    RecordWire limits input fields state size record := by
  unfold readRecord at success
  dsimp only at success
  split at success
  · contradiction
  obtain ⟨metadata, metadataOk, success⟩ := bind_ok success
  split at success
  · contradiction
  rename_i physicalFits
  obtain ⟨physical, cut, success⟩ := bind_ok success
  split at success
  · rename_i layout
    obtain ⟨_, rows, success⟩ := bind_ok success
    obtain ⟨buffers, expanded, success⟩ := bind_ok success
    obtain ⟨same, sameBuffers, columns⟩ := decodeColumns_sound success
    have checked := BodyCompression.Lz4Frame.Multi.readBody_sound (mapError_ok expanded)
    have read := mapError_ok cut
    refine ⟨(readEnvelope_iff _ _ _ _ source).mp envelope,
      same.symm ▸ mapError_ok metadataOk, metadata_exact source envelope,
      ⟨physical, same.symm ▸ read, same.symm ▸ (body_exact source read).2,
        same.symm ▸ layout, same.symm ▸ sameBuffers.symm ▸ checked⟩,
      same.symm ▸ sameBuffers.symm ▸ columns, ?_⟩
    obtain ⟨rowsFit, cellsFit⟩ := budget_rows (mapError_ok rows)
    unfold Budget.Within Record.charge
    rw [same, sameBuffers]
    refine ⟨rowsFit, cellsFit, Nat.le_of_not_gt physicalFits, ?_, ?_, checked.blocks, checked.work⟩
    · simpa [List.map_map, Function.comp_def, Budget.bodyLimits] using checked.physical.compressedBound
    · simpa [List.map_map, Function.comp_def, Budget.bodyLimits] using checked.physical.expandedBound
  · contradiction

theorem next_step {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {state next : State} {record : Record fields}
    (accepted : readNext limits input fields state = .ok (some (record, next))) :
    ∃ size, readEnvelope limits.observation.ipc input state.offset = .ok (.metadata size) ∧
      0 < state.remaining ∧ readRecord limits input fields state size = .ok record ∧
      next = state.advance size record := by
  unfold readNext at accepted
  cases frame : readEnvelope limits.observation.ipc input state.offset with
  | error cause => simp [frame] at accepted
  | ok kind =>
    cases kind with
    | eos => by_cases ending : state.offset + 8 = input.len <;> simp [frame, ending] at accepted
    | metadata size =>
      by_cases fuel : state.remaining = 0
      · simp [frame, fuel] at accepted
      · cases read : readRecord limits input fields state size with
        | error cause => simp [frame, fuel, read, Except.mapError, Except.map] at accepted
        | ok value =>
          simp [frame, fuel, read, Except.mapError, Except.map] at accepted
          obtain ⟨rfl, rfl⟩ := accepted
          exact ⟨size, rfl, Nat.pos_of_ne_zero fuel, read, rfl⟩

theorem readNext_sound {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {state next : State} {record : Record fields} (source : input.wf = true)
    (accepted : readNext limits input fields state = .ok (some (record, next))) :
    ∃ size, RecordWire limits input fields state size record ∧ next = state.advance size record := by
  obtain ⟨size, envelope, _, decoded, advance⟩ := next_step accepted
  exact ⟨size, record_sound source envelope decoded, advance⟩

theorem prefix_bounds {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {state final : State} {records : List (Record fields)} (source : input.wf = true)
    (path : Prefix limits input fields state records final) :
    records.length ≤ state.remaining ∧ (totalRecords records).Within state.budget := by
  induction path with
  | stop => simp [totalRecords, Budget.Within]
  | next first rest ih =>
    obtain ⟨size, _, positive, _, advance⟩ := next_step first
    obtain ⟨_, verified, _⟩ := readNext_sound source first
    obtain ⟨count, quotas⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [advance, State.advance] at count
      simp only [List.length_cons]
      omega
    · have fits := verified.within
      rw [advance] at quotas
      unfold Budget.Within at *
      simp only [totalRecords, List.foldr_cons, State.advance, Budget.subtract, Budget.add,
        Quota.remaining] at *
      omega

theorem readNext_eos {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {state : State} :
    readNext limits input fields state = .ok none ↔
      readEnvelope limits.observation.ipc input state.offset = .ok .eos ∧ state.offset + 8 = input.len := by
  cases frame : readEnvelope limits.observation.ipc input state.offset with
  | error cause => simp [readNext, frame]
  | ok kind =>
    cases kind with
    | eos => by_cases exactEnding : state.offset + 8 = input.len <;> simp [readNext, frame, exactEnding]
    | metadata size =>
      by_cases fuel : state.remaining = 0
      · simp [readNext, frame, fuel]
      · cases decoded : readRecord limits input fields state size <;>
          simp [readNext, frame, fuel, decoded, Except.map, Except.mapError]

open Silmaril.Relational

private theorem pull_exact (limits : BodyCompression.Lz4Frame.Multi.Stream.Limits)
    (input : KBytes) (fields : List Field) (state : State)
    (before : List (MixedFlat.Events.Batch (schema fields))) :
    ∃ records final stop,
      Arrow.Events.BatchReader.read.pull (reader limits) (schema fields) (state.remaining + 1) (.at input fields state) before =
        ⟨before.reverse ++ records.map Record.event, stop⟩ ∧
      Prefix limits input fields state records final ∧ StopsAt limits input fields final stop := by
  cases step : readNext limits input fields state with
  | error cause =>
    refine ⟨[], state, .readError cause, ?_, .stop, step⟩
    simp [Arrow.Events.BatchReader.read.pull, reader, step, Except.map]
  | ok available =>
    cases available with
    | none =>
      refine ⟨[], state, .eos, ?_, .stop, step⟩
      simp [Arrow.Events.BatchReader.read.pull, reader, step, Except.map]
    | some pair =>
      obtain ⟨record, next⟩ := pair
      obtain ⟨size, _, positive, _, advance⟩ := next_step step
      have fuel : state.remaining = next.remaining + 1 := by
        simp [advance, State.advance]
        omega
      obtain ⟨rest, final, stop, rebuilt, tail, stops⟩ := pull_exact limits input fields next (record.event :: before)
      refine ⟨record :: rest, final, stop, ?_, .next step tail, stops⟩
      rw [Arrow.Events.BatchReader.read.pull]
      simp only [reader, step, Except.map, Option.map_some]
      rw [fuel, List.map_cons]
      simpa only [reader, Except.map, List.reverse_cons, List.append_assoc, List.singleton_append] using rebuilt
termination_by state.remaining
decreasing_by omega

theorem admit_exact {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {start : Nat} (opened : admit limits input = .ok (fields, start)) :
    input.wf = true ∧ input.len ≤ limits.wireBytes ∧
    ∃ size, start = 8 + size ∧ EnvelopeWire limits.observation.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      BodyCompression.readSchema limits.observation.ipc (input.slice 8 size) = .ok fields := by
  unfold admit at opened
  obtain ⟨_, source, opened⟩ := bind_ok opened
  have valid : input.wf = true ∧ input.len ≤ limits.wireBytes := by
    unfold BodyCompression.Stream.Internal.checkSource at source
    split at source
    · contradiction
    split at source
    · contradiction
    split at source
    · contradiction
    simp_all [openingLimits]
  obtain ⟨envelope, frame, opened⟩ := bind_ok opened
  cases envelope with
  | eos => contradiction
  | metadata size =>
    obtain ⟨actual, schema, opened⟩ := bind_ok opened
    cases opened
    have frame := mapError_ok frame
    have schema := mapError_ok schema
    unfold BodyCompression.Internal.openSchema at schema
    obtain ⟨_, _, schema⟩ := bind_ok schema
    obtain ⟨_, _, schema⟩ := bind_ok schema
    exact ⟨valid.1, valid.2, size, rfl, (readEnvelope_iff _ _ _ _ valid.1).mp frame,
      metadata_exact valid.1 frame, mapError_ok schema⟩

theorem readAll_exact {limits : BodyCompression.Lz4Frame.Multi.Stream.Limits} {input : KBytes}
    {fields : List Field} {start : Nat}
    (opened : admit limits input = .ok (fields, start)) :
    ∃ records final stop,
      readAll limits input = .ok ⟨schema fields, ⟨records.map Record.event, stop⟩⟩ ∧
      Prefix limits input fields (State.initial limits start) records final ∧
      StopsAt limits input fields final stop := by
  obtain ⟨records, final, stop, exactPull, path, terminal⟩ :=
    pull_exact limits input fields (State.initial limits start) []
  refine ⟨records, final, stop, ?_, path, terminal⟩
  simpa [readAll, Arrow.Events.BatchReader.read, reader, opened, Except.map, Except.mapError, State.initial]
    using (congrArg (fun trace => (Except.ok ⟨schema fields, trace⟩ : EventStream)) exactPull)

end Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Stream
