module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
public import Silmaril.Proofs.Formats.Arrow.BodyCompression.BufferComplete
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Complete
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the BUFFER/ZSTD record reader `readBatch` over
`BatchWire`, with exact logical buffers and typed columns. The reader decodes
columns from its own expanded buffers, whose byte trees may differ from the
witness's, so the column relation is carried across equal byte contents. -/

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.BatchComplete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Internal

/-! ## Equal byte contents -/

private def Same (a b : KBytes) : Prop := a.wf = true ∧ b.wf = true ∧ a.toList = b.toList

private theorem Same.len {a b : KBytes} (same : Same a b) : a.len = b.len := by
  rw [← KBytes.length_toList a same.1, ← KBytes.length_toList b same.2.1, same.2.2]

private theorem Same.readLE {a b : KBytes} (same : Same a b) (offset width : Nat) :
    a.readLE offset width = b.readLE offset width := by
  rw [KBytes.readLE_eq a same.1, KBytes.readLE_eq b same.2.1, same.2.2]

private theorem Same.get? {a b : KBytes} (same : Same a b) (index : Nat) :
    a.get? index = b.get? index := by
  rw [KBytes.get?_eq a same.1, KBytes.get?_eq b same.2.1, same.2.2]

private theorem Same.slice {a b : KBytes} (same : Same a b) {offset width : Nat}
    (inside : offset + width ≤ a.len) : Same (a.slice offset width) (b.slice offset width) := by
  have inside' : offset + width ≤ b.len := same.len ▸ inside
  refine ⟨KBytes.wf_slice _ _ _ same.1 inside, KBytes.wf_slice _ _ _ same.2.1 inside', ?_⟩
  rw [KBytes.toList_slice _ _ _ same.1 inside, KBytes.toList_slice _ _ _ same.2.1 inside', same.2.2]

private theorem Same.toByteArray {a b : KBytes} (same : Same a b) :
    a.toByteArray = b.toByteArray := by
  simp [KBytes.toByteArray, same.2.2]

private theorem validAt_same {a b : KBytes} (same : Same a b) (index : Nat) :
    Body.validAt a index = Body.validAt b index := by
  simp [Body.validAt, same.len, same.get?]

private theorem offsetAt_same {a b : KBytes} (same : Same a b) (index : Nat) :
    Body.offsetAt a index = Body.offsetAt b index := by
  simp [Body.offsetAt, same.readLE]

private def SameBuffers : Body.ColumnBuffers → Body.ColumnBuffers → Prop
  | .int32 validity values, .int32 validity' values' =>
    Same validity validity' ∧ Same values values'
  | .utf8 validity offsets data, .utf8 validity' offsets' data' =>
    Same validity validity' ∧ Same offsets offsets' ∧ Same data data'
  | _, _ => False

private theorem SameBuffers.validity {a b : Body.ColumnBuffers} (same : SameBuffers a b) :
    Same a.validity b.validity := by
  cases a <;> cases b <;> simp_all [SameBuffers, Body.ColumnBuffers.validity]

private theorem cellWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b) (index : Nat)
    (value : Option Value) (cell : Body.CellWire a index value) : Body.CellWire b index value := by
  obtain ⟨valid, hValid, rest⟩ := cell
  refine ⟨valid, by rw [← validAt_same same.validity]; exact hValid, ?_⟩
  cases a <;> cases b <;> simp only [SameBuffers] at same
  · obtain ⟨_, values⟩ := same
    obtain ⟨word, hWord, hValue⟩ := rest
    exact ⟨word, by rw [← values.readLE]; exact hWord, hValue⟩
  · obtain ⟨_, offsets, data⟩ := same
    obtain ⟨lo, hi, hLo, hHi, order, bound, rest⟩ := rest
    refine ⟨lo, hi, by rw [← offsetAt_same offsets]; exact hLo,
      by rw [← offsetAt_same offsets]; exact hHi, order, by rw [← data.len]; exact bound, ?_⟩
    split
    · rename_i isValid
      simp only [isValid, ite_true] at rest
      obtain ⟨text, hText, hValue⟩ := rest
      refine ⟨text, ?_, hValue⟩
      rw [← (data.slice (by omega : lo + (hi - lo) ≤ _)).toByteArray]
      exact hText
    · rename_i isValid
      simpa [isValid] using rest

private theorem cellsWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b) :
    ∀ (indices : List Nat) (values : Column),
      Body.CellsWire a indices values → Body.CellsWire b indices values
  | [], [], _ => trivial
  | index :: indices, value :: values, ⟨cell, rest⟩ =>
    ⟨cellWire_same same index value cell, cellsWire_same same indices values rest⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

private theorem columnWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b)
    {node : FieldNode}
    {values : Column} (wire : Body.ColumnWire node a values) : Body.ColumnWire node b values := by
  obtain ⟨bitmap, payload, cells, count⟩ := wire
  refine ⟨?_, ?_, cellsWire_same same _ _ cells, count⟩
  · unfold Body.BitmapExtent at *; rw [← same.validity.len]; exact bitmap
  · cases a <;> cases b <;> simp only [SameBuffers] at same
    · obtain ⟨_, values'⟩ := same
      simp only [Body.PayloadExtent] at *; rw [← values'.len]; exact payload
    · obtain ⟨_, offsets, data⟩ := same
      simp only [Body.PayloadExtent] at *
      rw [← offsets.len, ← offsetAt_same offsets, ← data.len]; exact payload

/-! ## Columns over buffers with the same bytes -/

private def SameBytes : List ExpandedBuffer → List ExpandedBuffer → Prop
  | [], [] => True
  | buffer :: buffers, buffer' :: buffers' =>
    Same buffer.bytes buffer'.bytes ∧ SameBytes buffers buffers'
  | _, _ => False

private theorem sameBytes_of :
    ∀ {buffers buffers' : List ExpandedBuffer},
      buffers.map (·.bytes.toList) = buffers'.map (·.bytes.toList) →
      (∀ buffer ∈ buffers, buffer.bytes.wf = true) →
      (∀ buffer ∈ buffers', buffer.bytes.wf = true) → SameBytes buffers buffers'
  | [], [], _, _, _ => trivial
  | [], _ :: _, same, _, _ => by simp at same
  | _ :: _, [], same, _, _ => by simp at same
  | buffer :: buffers, buffer' :: buffers', same, wf, wf' => by
    simp only [List.map_cons, List.cons.injEq] at same
    exact ⟨(⟨wf buffer List.mem_cons_self, wf' buffer' List.mem_cons_self, same.1⟩ :
        Same buffer.bytes buffer'.bytes),
      sameBytes_of same.2 (fun b m => wf b (List.mem_cons_of_mem _ m))
        (fun b m => wf' b (List.mem_cons_of_mem _ m))⟩

private theorem nextColumn_same {type : FieldType} {buffers buffers' rest : List ExpandedBuffer}
    {physical : Body.ColumnBuffers} (same : SameBytes buffers buffers')
    (next : nextColumnUsing ExpandedBuffer.bytes type buffers = some (physical, rest)) :
    ∃ physical' rest', nextColumnUsing ExpandedBuffer.bytes type buffers' =
      some (physical', rest') ∧ SameBuffers physical physical' ∧ SameBytes rest rest' := by
  match type, buffers, buffers', same, next with
  | .int32, validity :: values :: tail, validity' :: values' :: tail', same, next =>
    simp only [nextColumnUsing, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl, rfl⟩ := next
    exact ⟨_, _, rfl, ⟨same.1, same.2.1⟩, same.2.2⟩
  | .utf8, validity :: offsets :: data :: tail, validity' :: offsets' :: data' :: tail',
      same, next =>
    simp only [nextColumnUsing, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl, rfl⟩ := next
    exact ⟨_, _, rfl, ⟨same.1, same.2.1, same.2.2.1⟩, same.2.2.2⟩

private theorem columns_transfer :
    ∀ {fields : List Field} {nodes : List FieldNode} {buffers buffers' : List ExpandedBuffer}
      {columns : List Column}, SameBytes buffers buffers' →
      ColumnsWireUsing ExpandedBuffer.bytes fields nodes buffers columns →
      ColumnsWireUsing ExpandedBuffer.bytes fields nodes buffers' columns
  | [], [], [], [], [], _, _ => trivial
  | field :: fields, node :: nodes, buffers, buffers', column :: columns, same, wire => by
    obtain ⟨physical, rest, next, columnWire, restWire⟩ := wire
    obtain ⟨physical', rest', next', sameBuffers, sameRest⟩ := nextColumn_same same next
    exact ⟨physical', rest', next', columnWire_same sameBuffers columnWire,
      columns_transfer sameRest restWire⟩
  | [], [], [], _ :: _, _, same, _ => same.elim
  | [], [], _ :: _, [], _, same, _ => same.elim
  | [], [], _ :: _, _ :: _, _, _, wire => wire.elim
  | [], [], [], [], _ :: _, _, wire => wire.elim
  | [], _ :: _, _, _, _, _, wire => wire.elim
  | _ :: _, [], _, _, _, _, wire => wire.elim
  | _ :: _, _ :: _, _, _, [], _, wire => wire.elim

/-! ## `readBatch` over `BatchWire` -/

/-- Completeness of the BUFFER/ZSTD record reader over `BatchWire`. The
reader returns the witness's fields, metadata and typed columns exactly, and
buffers with the same plans and logical bytes (well-formed trees that may
differ from the witness's).

The witness discharges the metadata size caps (the schema and metadata reads
check them), the body cap, the declared length and alignment, body
well-formedness, the batch layout, the observation budget, descriptor
planning, the aggregate expansion budget and every expansion. The remaining
admission premises are guards that `BatchWire` does not mention:

* the `compactSource 32` rope guard on the schema, record and body bytes;
* the schema-name budget: the name charge `schemaNameBytes` computes, within
  `limits.schemaNameBytes` (a computational premise);
* the per-buffer and compressed-byte budgets, stated declaratively;
* the frame-work preflight `measureFrameWork` on the witness's plans (a
  computational premise). -/
theorem readBatch_complete {limits : BodyCompression.Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed)
    (compactSchema : compactSource 32 schema = true)
    (compactRecord : compactSource 32 record = true)
    (compactBody : compactSource 32 body = true)
    (names : ∃ charged, schemaNameBytes limits.observation.ipc schema = .ok charged ∧
      charged ≤ limits.schemaNameBytes)
    (perBuffer : ∀ buffer ∈ observed.buffers,
      BufferComplete.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (observed.buffers.map (BufferComplete.wireCharge ·.plan)).sum ≤
      limits.compressedBytes)
    (frameWork : ∃ work,
      measureFrameWork limits body (observed.buffers.map (·.plan)) = .ok work) :
    ∃ out, readBatch limits schema record body = .ok out ∧ out.fields = observed.fields ∧
      out.metadata = observed.metadata ∧ out.buffers.map (·.plan) = observed.buffers.map (·.plan) ∧
      out.buffers.map (·.bytes.toList) = observed.buffers.map (·.bytes.toList) ∧
      out.columns = observed.columns := by
  obtain ⟨schemaExact, metadataExact, source, extent, aligned, bodyBound, layout, budget,
    descriptors, exact, expandedBound, columnsWire⟩ := wire
  obtain ⟨charged, chargedOk, chargedFits⟩ := names
  obtain ⟨work, measured⟩ := frameWork
  have schemaLen := readSchema_len schemaExact
  have recordLen := readMetadata_len metadataExact
  have sizes : checkInputSizes limits.observation.ipc schema record body = .ok () := by
    simp [checkInputSizes, Nat.not_lt.mpr schemaLen, Nat.not_lt.mpr recordLen,
      Nat.not_lt.mpr bodyBound]
  have opened : openSchema limits schema = .ok observed.fields := by
    simp [openSchema, checkSource, compactSchema, checkSchemaNames, chargedOk,
      Nat.not_lt.mpr chargedFits, schemaExact, Except.mapError, bind, Except.bind, pure,
      Except.pure]
  have recordOk : openRecord limits.observation.ipc observed.fields record =
      .ok observed.metadata := by
    simp [openRecord, checkSource, compactRecord, metadataExact, Except.mapError, bind,
      Except.bind]
  have buffersFit : BuffersFit body.len 0 observed.metadata.batch.buffers := layout.2.2.2
  have buffersWire : BuffersWire limits body observed.metadata.batch.buffers observed.buffers :=
    ⟨source, buffersFit, descriptors, exact, expandedBound⟩
  have wiresEq : observed.metadata.batch.buffers =
      (observed.buffers.map (·.plan)).map (·.wire) := by
    rw [← descriptors, List.map_map]; rfl
  have inside : ∀ buffer ∈ observed.buffers,
      buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len := by
    intro buffer member
    exact (BuffersFit.mem_fits buffersFit
      (descriptors ▸ List.mem_map_of_mem (f := (·.plan.wire)) member)).2.2
  have planned := BufferComplete.planBuffers_complete (body := body) (index := 0)
    (plans := observed.buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, member', rfl⟩ := List.mem_map.mp member
      exact (exact buffer member').1)
  rw [← wiresEq] at planned
  have expansion := BufferComplete.checkExpansion_of_buffersWire buffersWire
  have charges := BufferComplete.measureBufferBytes_complete (limits := limits)
    (plans := observed.buffers.map (·.plan)) (by
      intro plan member
      obtain ⟨buffer, member', rfl⟩ := List.mem_map.mp member
      rw [← (exact buffer member').2.2.1]
      exact perBuffer buffer member')
    (by rw [List.map_map]; exact compressed)
  obtain ⟨frame, validated⟩ := (validateBatch_iff observed.fields observed.metadata.batch body).2
    (extent ▸ layout)
  have prepared : prepare limits observed.fields observed.metadata body =
      .ok ⟨observed.buffers.map (·.plan), work,
        (observed.buffers.map (·.plan)).map BufferComplete.wireCharge |>.sum⟩ := by
    have extentOk : checkBodyExtent observed.metadata.bodyLength body.len = .ok () := by
      simp [checkBodyExtent, extent, aligned]
    simp [prepare, extentOk, checkSource, compactBody, checkBodySource, source, validated,
      budget, prepareBuffers, planned, expansion, measured, charges, Except.mapError, bind,
      Except.bind, pure, Except.pure]
  obtain ⟨out, expanded, plans, lists, wf⟩ := BufferComplete.expandBuffers_complete source
    (index := 0) (buffers := observed.buffers)
    fun buffer member => ⟨inside buffer member, exact buffer member⟩
  have transferred := columns_transfer (sameBytes_of lists.symm
    (fun buffer member => (exact buffer member).2.1) wf) columnsWire
  have columnsOk := Complete.readColumnsUsing_complete 0 transferred
  refine ⟨⟨observed.fields, observed.metadata, out, observed.columns⟩, ?_, rfl, rfl, plans,
    lists, rfl⟩
  simp [readBatch, sizes, opened, recordOk, prepared, decodePrepared, expanded, columnsOk, bind,
    Except.bind, pure, Except.pure]

theorem names_iff {limits : BodyCompression.Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed) :
    (∃ charged, schemaNameBytes limits.observation.ipc schema = .ok charged ∧
        charged ≤ limits.schemaNameBytes) ↔
      (observed.fields.map (·.name.utf8ByteSize)).sum ≤ limits.schemaNameBytes := by
  rw [schemaNameBytes_of_readSchema wire.schemaExact]
  constructor
  · rintro ⟨charged, same, fits⟩
    cases same
    exact fits
  · intro fits
    exact ⟨_, rfl, fits⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression.BatchComplete
