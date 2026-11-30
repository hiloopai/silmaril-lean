module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream

open Silmaril.Formats
open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem source_wf {depth : Nat} {input : KBytes}
    (accepted : boundedSource depth input = true) : input.wf = true := by
  induction depth generalizing input with
  | zero => cases input <;> simp_all [boundedSource, KBytes.wf]
  | succ depth ih =>
    cases input with
    | leaf => rfl
    | node size left right =>
      simp only [boundedSource, Bool.and_eq_true] at accepted
      simp only [KBytes.wf, Bool.and_eq_true]
      exact ⟨⟨accepted.1.1.2, ih accepted.1.2⟩, ih accepted.2⟩

private theorem expandCell_reference (dictionary : DictionaryValues) (row : Nat)
    (index : Option Int32) :
    (expandCell dictionary.toArray row index).toOption = referenceCell dictionary index := by
  cases index with
  | none => rfl
  | some index =>
    simp only [expandCell, referenceCell, List.getElem?_toArray]
    split
    · rfl
    · cases dictionary[index.toInt.toNat]? <;> rfl

theorem expand_reference (dictionary : DictionaryValues) (indices : Indices) (row : Nat) :
    (expandFrom dictionary.toArray indices row).toOption = referenceExpand dictionary indices := by
  induction indices generalizing row with
  | nil => rfl
  | cons index rest ih =>
    have tail := ih (row + 1)
    unfold expandFrom at tail ⊢
    unfold referenceExpand at tail ⊢
    simp only [List.zipIdx_cons, List.mapM_cons]
    rw [← expandCell_reference dictionary row index, ← tail]
    cases expandCell dictionary.toArray row index <;>
      cases ((rest.zipIdx (row + 1)).mapM fun (value, pos) =>
        expandCell dictionary.toArray pos value) <;> rfl

theorem column_using_wire {α : Type} {bytes : α → KBytes} {kind : Arrow.FieldType}
    {nodes : List FieldNode} {descriptors : List α} {column : Column}
    (success : readColumnUsing bytes kind nodes descriptors = .ok column) :
    ∃ node buffers, nodes = [node] ∧ Body.nextColumnUsing bytes kind descriptors = some (buffers, []) ∧
      Body.ColumnWire node buffers column := by
  unfold readColumnUsing at success
  rcases nodes with _ | ⟨node, _ | ⟨other, rest⟩⟩
  · contradiction
  · cases found : Body.nextColumnUsing bytes kind descriptors with
    | none => simp [found, throw] at success
    | some pair =>
      rcases pair with ⟨buffers, _ | ⟨other, rest⟩⟩
      · simp only [found] at success
        exact ⟨node, buffers, rfl, rfl, (Body.readColumn_iff ..).mp (mapError_ok success)⟩
      · simp [found, throw] at success
  · contradiction

theorem column_wire {limits : Dictionary.Stream.Limits} {input : KBytes} {offset : Nat}
    {message : BatchMessage} {field : Arrow.Field} {column : Column}
    (wf : input.wf = true)
    (success : readColumn limits input offset message field = .ok column) :
    ColumnWire input offset message field column := by
  unfold readColumn at success
  obtain ⟨body, bodyOk, success⟩ := bind_ok success
  obtain ⟨frame, frameOk, success⟩ := bind_ok success
  have valid := mapError_ok frameOk
  have fits := ((validateBatch_iff ..).mp ⟨frame, valid⟩)
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  obtain ⟨node, buffers, nodes, used, typed⟩ := column_using_wire success
  have bytes := body_exact wf (mapError_ok bodyOk)
  exact ⟨body, node, buffers, bytes.1, bytes.2, fits, nodes, used, typed⟩

theorem next_using_wire {parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage}
    {limits : Dictionary.Stream.Limits} {input : KBytes} {offset size : Nat}
    {message : BatchMessage} (wf : input.wf = true)
    (success : readNextUsing parse limits input offset = .ok (some (size, message))) :
    MessageWireUsing parse limits input offset size message := by
  unfold readNextUsing at success
  obtain ⟨envelope, opened, success⟩ := bind_ok success
  cases envelope with
  | eos => simp [Pure.pure, Except.pure] at success
  | metadata n =>
    obtain ⟨parsed, metadata, success⟩ := bind_ok success
    change Except.ok (some (n, parsed)) = _ at success
    simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    have frame := mapError_ok opened
    exact ⟨(readEnvelope_iff _ _ _ _ wf).mp frame, metadata_exact wf frame, mapError_ok metadata⟩

theorem next_wire {limits : Dictionary.Stream.Limits} {input : KBytes} {offset size : Nat}
    {message : BatchMessage} (wf : input.wf = true)
    (success : readNext limits input offset = .ok (some (size, message))) :
    MessageWire limits input offset size message :=
  let wire := next_using_wire wf success
  ⟨wire.envelope, wire.metadataBytes, wire.metadata⟩

theorem eos_using_wire {parse : Arrow.Limits → KBytes → Except Arrow.Error BatchMessage}
    {limits : Dictionary.Stream.Limits} {input : KBytes} {offset : Nat}
    (wf : input.wf = true) (success : readNextUsing parse limits input offset = .ok none) :
    EnvelopeWire limits.ipc input.toList offset .eos := by
  unfold readNextUsing at success
  obtain ⟨envelope, opened, success⟩ := bind_ok success
  cases envelope with
  | metadata size =>
    obtain ⟨_, _, success⟩ := bind_ok success
    simp [Pure.pure, Except.pure] at success
  | eos => exact (readEnvelope_iff _ _ _ _ wf).mp (mapError_ok opened)

theorem finish_wire {limits : Dictionary.Stream.Limits} {input : KBytes}
    {ordinal offset : Nat} (wf : input.wf = true) (success : readNext limits input offset = .ok none) :
    StopsAt limits input ordinal offset (finish input ordinal offset) := by
  unfold readNext at success
  obtain ⟨envelope, opened, success⟩ := bind_ok success
  cases envelope with
  | metadata size =>
    obtain ⟨_, _, success⟩ := bind_ok success
    simp [Pure.pure, Except.pure] at success
  | eos =>
    unfold finish
    split
    · exact .eos ((readEnvelope_iff _ _ _ _ wf).mp (mapError_ok opened)) ‹_›
    · exact .failed .trailingBytes

theorem dictionary_wire {limits : Dictionary.Stream.Limits} {input : KBytes} {offset : Nat}
    {field : Dictionary.Field} {message : BatchMessage} {dictionary : DictionaryValues}
    (wf : input.wf = true)
    (success : readDictionary limits input offset field message = .ok dictionary) :
    message.kind = .dictionary field.id false ∧ message.metadata.rowCount ≤ limits.entries ∧
      ∃ column, ColumnWire input offset message valueField column ∧ dictionary = column.map utf8? := by
  unfold readDictionary at success
  cases kind : message.kind with
  | record => simp [kind] at success
  | dictionary id delta =>
    simp only [kind] at success
    obtain ⟨_, idOk, success⟩ := bind_ok success
    have idEq : field.id = id := by
      unfold checkId at idOk
      split at idOk
      · assumption
      · contradiction
    cases delta with
    | true => contradiction
    | false =>
      by_cases bound : message.metadata.rowCount ≤ limits.entries
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr bound] at success
        obtain ⟨column, columnOk, success⟩ := bind_ok success
        cases success
        exact ⟨congrArg (fun id => BatchKind.dictionary id false) idEq.symm, bound,
          column, column_wire wf columnOk, rfl⟩
      · simp [Nat.lt_of_not_ge bound] at success

theorem record_wire {limits : Dictionary.Stream.Limits} {input : KBytes} {offset rows : Nat}
    {field : Dictionary.Field} {message : BatchMessage} {dictionary : DictionaryValues} {batch : Batch}
    (wf : input.wf = true)
    (success : readRecord limits input offset field dictionary.toArray rows message = .ok batch) :
    message.metadata.rowCount ≤ rows ∧
      (∃ column, ColumnWire input offset message (indexField field) column ∧
        batch.indices = column.map int32?) ∧
      referenceExpand dictionary batch.indices = some batch.values := by
  unfold readRecord at success
  by_cases bound : message.metadata.rowCount ≤ rows
  · simp only [Nat.not_lt.mpr bound, ↓reduceIte] at success
    obtain ⟨column, columnOk, success⟩ := bind_ok success
    obtain ⟨values, expanded, success⟩ := bind_ok success
    cases success
    refine ⟨bound, ⟨column, column_wire wf columnOk, rfl⟩, ?_⟩
    rw [← expand_reference dictionary _ 0, expanded]
    rfl
  · simp [Nat.lt_of_not_ge bound] at success

private theorem records_wire {limits : Dictionary.Stream.Limits} {input : KBytes}
    {field : Dictionary.Field} {dictionary : DictionaryValues} (wf : input.wf = true)
    (fuel ordinal offset rows : Nat) :
    RecordsWire limits input field dictionary fuel ordinal offset rows
      (readRecords limits input field dictionary.toArray fuel ordinal offset rows).1
      (readRecords limits input field dictionary.toArray fuel ordinal offset rows).2 := by
  rw [readRecords]
  cases next : readNext limits input offset with
  | error cause => exact .stop (.failed cause)
  | ok nextFrame =>
    cases nextFrame with
    | none => exact .stop (finish_wire wf next)
    | some pair =>
      obtain ⟨size, message⟩ := pair
      cases kind : message.kind with
      | dictionary id delta =>
        simp only [kind]
        exact .stop (.failed (dictionaryAfterLoad field id delta))
      | record =>
        simp only [kind]
        cases fuel with
        | zero => exact .stop (.failed .batchLimit)
        | succ more =>
          cases decoded : readRecord limits input (offset + 8 + size) field
              dictionary.toArray rows message with
          | error cause => simpa [decoded] using
              (RecordsWire.stop (.failed cause) :
                RecordsWire limits input field dictionary (more + 1) ordinal offset rows []
                  (.failed ordinal offset cause))
          | ok batch =>
            obtain ⟨bound, indices, expanded⟩ := record_wire wf decoded
            have rest := records_wire wf more (ordinal + 1) (offset + 8 + size + message.bodyLength)
              (rows - message.metadata.rowCount) (limits := limits) (field := field) (dictionary := dictionary)
            simpa [decoded] using
              RecordsWire.record (next_wire wf next) kind bound indices expanded rest
termination_by fuel

private theorem suffix_wire {limits : Dictionary.Stream.Limits} {input : KBytes}
    {field : Dictionary.Field} {offset : Nat} (wf : input.wf = true) :
    let trace := readAfterSchema limits input field offset
    SuffixWire limits input trace.field offset trace.dictionary trace.batches trace.termination := by
  dsimp only [readAfterSchema]
  cases next : readNext limits input offset with
  | error cause => exact .stop (.failed cause)
  | ok nextFrame =>
    cases nextFrame with
    | none => exact .stop (finish_wire wf next)
    | some pair =>
      obtain ⟨size, message⟩ := pair
      cases loaded : readDictionary limits input (offset + 8 + size) field message with
      | error cause => simpa [loaded] using
          (SuffixWire.stop (.failed cause) : SuffixWire limits input field offset none [] (.failed 0 offset cause))
      | ok dictionary =>
        obtain ⟨kind, bound, values⟩ := dictionary_wire wf loaded
        simpa [loaded] using SuffixWire.loaded (next_wire wf next) kind bound values
          (records_wire wf limits.ipc.batches 1 (offset + 8 + size + message.bodyLength) limits.totalRows)

theorem openWith_wire {α : Type} {parse : Arrow.Limits → KBytes → Except Arrow.Error α}
    {limits : Dictionary.Stream.Limits} {input : KBytes} {size : Nat} {schema : α}
    (success : openWith parse limits input = .ok (size, schema)) :
    input.len ≤ limits.wireBytes ∧ input.wf = true ∧
    EnvelopeWire limits.ipc input.toList 0 (.metadata size) ∧
    (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
    parse limits.ipc (input.slice 8 size) = .ok schema := by
  unfold openWith at success
  by_cases bound : input.len ≤ limits.wireBytes
  · by_cases valid : boundedSource 32 input = true
    · simp only [Nat.not_lt.mpr bound, ↓reduceIte, valid, Bool.not_true, Bool.false_eq_true] at success
      obtain ⟨envelope, opened, success⟩ := bind_ok success
      cases envelope with
      | eos => contradiction
      | metadata length =>
        obtain ⟨parsed, schema, success⟩ := bind_ok success
        cases success
        have wf := source_wf valid
        have frame := mapError_ok opened
        exact ⟨bound, wf, (readEnvelope_iff _ _ _ _ wf).mp frame,
          metadata_exact wf frame, mapError_ok schema⟩
    · simp [Nat.not_lt.mpr bound, valid] at success
  · simp [Nat.lt_of_not_ge bound] at success

theorem openSchemaFor_wire {replacement : Bool} {limits : Dictionary.Stream.Limits} {input : KBytes}
    {size : Nat} {field : Dictionary.Field}
    (success : openSchemaFor replacement limits input = .ok (size, field)) :
    SchemaWire limits input size field replacement :=
  let ⟨bound, wf, envelope, bytes, schema⟩ := openWith_wire success
  ⟨bound, wf, envelope, bytes, schema⟩

theorem openSchema_wire {limits : Dictionary.Stream.Limits} {input : KBytes}
    {size : Nat} {field : Dictionary.Field}
    (success : openSchema limits input = .ok (size, field)) : SchemaWire limits input size field :=
  openSchemaFor_wire success

theorem read_wire {limits : Dictionary.Stream.Limits} {input : KBytes} {trace : Trace}
    (success : Dictionary.Stream.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Dictionary.Stream.read at success
  obtain ⟨⟨size, field⟩, opened, success⟩ := bind_ok success
  cases success
  have schema := openSchema_wire opened
  exact ⟨schema.wireBound, schema.source, size, schema.envelope, schema.metadataBytes,
    schema.metadata, suffix_wire schema.source⟩

private theorem cells_length {buffers : Body.ColumnBuffers} {positions : List Nat} {column : Column}
    (wire : Body.CellsWire buffers positions column) : column.length = positions.length := by
  induction positions generalizing column with
  | nil => cases column <;> simp_all [Body.CellsWire]
  | cons position positions ih =>
    cases column with
    | nil => exact False.elim wire
    | cons value column =>
      exact congrArg Nat.succ (ih wire.2)

theorem column_length {input : KBytes} {offset : Nat} {message : BatchMessage}
    {field : Arrow.Field} {column : Column} (wire : ColumnWire input offset message field column) :
    column.length = message.metadata.rowCount := by
  obtain ⟨_, node, _, _, _, fits, nodes, _, cells⟩ := wire
  have nodeFits := fits.2.2.1 (field, node) (by simp [nodes])
  calc
    column.length = node.length := by simpa only [List.length_range] using cells_length cells.2.2.1
    _ = message.metadata.rowCount := nodeFits.1

private theorem records_summary {limits : Dictionary.Stream.Limits} {input : KBytes}
    {field : Dictionary.Field} {dictionary : DictionaryValues} {fuel ordinal offset rows : Nat}
    {batches : List Batch} {termination : Termination}
    (wire : RecordsWire limits input field dictionary fuel ordinal offset rows batches termination) :
    batches.length ≤ fuel ∧ (batches.map (·.indices.length)).sum ≤ rows ∧
      termination.AtOrdinal (ordinal + batches.length) ∧
      ∀ batch ∈ batches, referenceExpand dictionary batch.indices = some batch.values := by
  induction wire with
  | stop stop => cases stop <;> simp [Termination.AtOrdinal]
  | record _ _ bound indices expansion _ ih =>
    obtain ⟨column, columnWire, indicesEq⟩ := indices
    have length := column_length columnWire
    refine ⟨Nat.succ_le_succ ih.1, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, indicesEq, List.length_map, length]
      omega
    · simpa [Nat.add_right_comm, Nat.add_assoc] using ih.2.2.1
    · simp only [List.mem_cons]
      intro batch member
      rcases member with rfl | member
      · exact expansion
      · exact ih.2.2.2 batch member

theorem trace_summary {limits : Dictionary.Stream.Limits} {input : KBytes} {trace : Trace}
    (wire : TraceWire limits input trace) :
    trace.batches.length ≤ limits.ipc.batches ∧
      (trace.batches.map (·.indices.length)).sum ≤ limits.totalRows ∧
      trace.termination.AtOrdinal (trace.dictionary.toList.length + trace.batches.length) ∧
      ∀ batch ∈ trace.batches, ∃ dictionary, trace.dictionary = some dictionary ∧
        referenceExpand dictionary batch.indices = some batch.values := by
  obtain ⟨_, _, _, _, suffix⟩ := wire.schema
  generalize trace.dictionary = dictionary, trace.batches = batches, trace.termination = termination at *
  cases suffix with
  | stop stop => cases stop <;> simp [Termination.AtOrdinal]
  | loaded _ _ _ _ records =>
    obtain ⟨batchBound, rowBound, ordinal, expanded⟩ := records_summary records
    exact ⟨batchBound, rowBound, ordinal, fun batch member => ⟨_, rfl, expanded batch member⟩⟩

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream
