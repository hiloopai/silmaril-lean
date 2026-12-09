module

public import Silmaril.Formats.Feather.V2.Defs
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V2.Complete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

/-! ## Byte-equivalent carriers

Two well-formed ropes with the same bytes have the same observations. -/

def Same (a b : KBytes) : Prop := a.wf = true ∧ b.wf = true ∧ a.toList = b.toList

theorem Same.len {a b : KBytes} (same : Same a b) : a.len = b.len := by
  rw [← KBytes.length_toList a same.1, ← KBytes.length_toList b same.2.1, same.2.2]

theorem Same.readLE {a b : KBytes} (same : Same a b) (offset width : Nat) :
    a.readLE offset width = b.readLE offset width := by
  rw [KBytes.readLE_eq a same.1, KBytes.readLE_eq b same.2.1, same.2.2]

theorem Same.get? {a b : KBytes} (same : Same a b) (index : Nat) :
    a.get? index = b.get? index := by
  rw [KBytes.get?_eq a same.1, KBytes.get?_eq b same.2.1, same.2.2]

theorem Same.slice {a b : KBytes} (same : Same a b) {offset width : Nat}
    (inside : offset + width ≤ a.len) : Same (a.slice offset width) (b.slice offset width) := by
  have inside' : offset + width ≤ b.len := same.len ▸ inside
  refine ⟨KBytes.wf_slice _ _ _ same.1 inside, KBytes.wf_slice _ _ _ same.2.1 inside', ?_⟩
  rw [KBytes.toList_slice _ _ _ same.1 inside, KBytes.toList_slice _ _ _ same.2.1 inside', same.2.2]

theorem Same.toByteArray {a b : KBytes} (same : Same a b) : a.toByteArray = b.toByteArray := by
  simp [KBytes.toByteArray, same.2.2]

theorem validAt_same {a b : KBytes} (same : Same a b) (index : Nat) :
    Body.validAt a index = Body.validAt b index := by
  simp [Body.validAt, same.len, same.get?]

theorem offsetAt_same {a b : KBytes} (same : Same a b) (index : Nat) :
    Body.offsetAt a index = Body.offsetAt b index := by
  simp [Body.offsetAt, same.readLE]

def SameBuffers : Body.ColumnBuffers → Body.ColumnBuffers → Prop
  | .int32 validity values, .int32 validity' values' =>
    Same validity validity' ∧ Same values values'
  | .utf8 validity offsets data, .utf8 validity' offsets' data' =>
    Same validity validity' ∧ Same offsets offsets' ∧ Same data data'
  | _, _ => False

theorem SameBuffers.validity {a b : Body.ColumnBuffers} (same : SameBuffers a b) :
    Same a.validity b.validity := by
  cases a <;> cases b <;> simp_all [SameBuffers, Body.ColumnBuffers.validity]

theorem cellWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b) (index : Nat)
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

theorem cellsWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b) :
    ∀ (indices : List Nat) (values : Column),
      Body.CellsWire a indices values → Body.CellsWire b indices values
  | [], [], _ => trivial
  | index :: indices, value :: values, ⟨cell, rest⟩ =>
    ⟨cellWire_same same index value cell, cellsWire_same same indices values rest⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem columnWire_same {a b : Body.ColumnBuffers} (same : SameBuffers a b) {node : FieldNode}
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

def Inside (body : KBytes) (descriptors : List Buffer) : Prop :=
  ∀ descriptor ∈ descriptors, descriptor.offset + descriptor.length ≤ body.len

theorem nextColumn_same {body body' : KBytes} (same : Same body body') {type : FieldType}
    {descriptors rest : List Buffer} {buffers : Body.ColumnBuffers}
    (inside : Inside body descriptors)
    (next : Body.nextColumn body type descriptors = some (buffers, rest)) :
    ∃ buffers', Body.nextColumn body' type descriptors = some (buffers', rest) ∧
      SameBuffers buffers buffers' ∧ Inside body rest := by
  match type, descriptors, next with
  | .int32, validity :: values :: tail, next =>
    simp only [Body.nextColumn, Body.nextColumnUsing, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl, rfl⟩ := next
    refine ⟨_, rfl, ⟨same.slice (inside _ (by simp)), same.slice (inside _ (by simp))⟩, ?_⟩
    intro d h; exact inside d (by simp [h])
  | .utf8, validity :: offsets :: data :: tail, next =>
    simp only [Body.nextColumn, Body.nextColumnUsing, Option.some.injEq, Prod.mk.injEq] at next
    obtain ⟨rfl, rfl⟩ := next
    refine ⟨_, rfl, ⟨same.slice (inside _ (by simp)), same.slice (inside _ (by simp)),
      same.slice (inside _ (by simp))⟩, ?_⟩
    intro d h; exact inside d (by simp [h])

theorem columnsWire_same {body body' : KBytes} (same : Same body body') :
    ∀ (fields : List Field) (nodes : List FieldNode) (descriptors : List Buffer)
      (columns : List Column), Inside body descriptors →
      Body.ColumnsWire body fields nodes descriptors columns →
      Body.ColumnsWire body' fields nodes descriptors columns
  | [], [], [], [], _, _ => trivial
  | field :: fields, node :: nodes, descriptors, column :: columns, inside, wire => by
    obtain ⟨buffers, rest, next, columnWire, restWire⟩ := wire
    obtain ⟨buffers', next', sameBuffers, insideRest⟩ := nextColumn_same same inside next
    exact ⟨buffers', rest, next', columnWire_same sameBuffers columnWire,
      columnsWire_same same fields nodes rest columns insideRest restWire⟩
  | [], [], _ :: _, _, _, wire => wire.elim
  | [], [], [], _ :: _, _, wire => wire.elim
  | [], _ :: _, _, _, _, wire => wire.elim
  | _ :: _, [], _, _, _, wire => wire.elim
  | _ :: _, _ :: _, _, [], _, wire => wire.elim

theorem inside_of_fits {fields : List Field} {body : KBytes} {batch : RecordBatch}
    (fits : batch.Fits fields body.len) : Inside body batch.buffers := by
  intro descriptor member
  exact (BuffersFit.mem_fits fits.2.2.2 member).2.2

/-! ## The index -/

theorem blocksFit_bound {footerStart : Nat} :
    ∀ {cursor : Nat} {blocks : List FileBlock}, BlocksFit footerStart cursor blocks →
      cursor + 8 ≤ footerStart
  | _, [], fits => Nat.le_of_eq fits
  | _, block :: rest, ⟨offset, _, metadata, _, _, _, restFits⟩ => by
    have := blocksFit_bound restFits
    simp only [FileBlock.endOffset] at this
    omega

theorem readIndex_of_wire {limits : ObservationLimits} {input : KBytes}
    {table : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (wire : _root_.Silmaril.Formats.Feather.V2.WholeWire limits input table) :
    ∃ index : Index input, readIndex limits.ipc input = .ok index ∧
      index.footer = wire.footer ∧ index.span = wire.span := by
  obtain ⟨message, hMessage, hHeader, hBodyLength⟩ := wire.schema.message
  have bound := blocksFit_bound wire.footerBlocks
  refine ⟨⟨wire.span, wire.footer, 16 + wire.schema.size, wire.footerBlocks⟩, ?_, rfl, rfl⟩
  simp only [readIndex, bind, Except.bind, wire.footerSpan, wire.footerRead, wire.schema.envelope,
    hMessage, hHeader, hBodyLength, wire.schemaMatches, wire.eos]
  rw [ite_eq_right (by omega)]
  simp [wire.footerBlocks, pure, Except.pure]

/-! ## One record -/

theorem checkBatch_wf {limits : ObservationLimits} {fields : List Field}
    {frame : BatchFrame fields} (checked : Body.checkBatch limits frame = .ok ()) :
    frame.body.wf = true := by
  unfold Body.checkBatch at checked
  cases h : frame.body.wf
  · simp [h, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at checked
  · rfl

theorem checkBatch_bodyBound {limits : ObservationLimits} {fields : List Field}
    {frame : BatchFrame fields} (checked : Body.checkBatch limits frame = .ok ()) :
    frame.body.len ≤ limits.ipc.bodyBytes := by
  simp only [Body.checkBatch] at checked
  split at checked
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  split at checked
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  split at checked
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at checked
  · rename_i h; omega

theorem checkBatch_same {limits : ObservationLimits} {fields : List Field}
    {metadata : RecordBatch} {body body' : KBytes} (same : Same body body')
    (layout : metadata.Fits fields body.len) (layout' : metadata.Fits fields body'.len) :
    Body.checkBatch limits ⟨metadata, body, layout⟩ =
      Body.checkBatch limits ⟨metadata, body', layout'⟩ := by
  simp only [Body.checkBatch, same.1, same.2.1, same.len]

theorem readBlock_of_record {limits : ObservationLimits} {input : KBytes} (index : Index input)
    {block : FileBlock} (member : block ∈ index.footer.blocks) {rows : List Row}
    (record : _root_.Silmaril.Formats.Feather.V2.RecordWire limits input index.footer.fields
      block rows) :
    ∃ frame, index.readBlock limits.ipc block member = .ok frame ∧
      decodeBatch limits frame = .ok rows ∧ frame.metadata.rowCount = record.metadata.rowCount := by
  obtain ⟨_, aligned, _, metadataAligned, bodyAligned, ending⟩ := index.block_range member
  have extent := index.span.extent
  have source := index.span.source
  simp only [FileBlock.endOffset] at ending
  have inside : block.offset + block.metadataLength + block.bodyLength ≤ input.len := by omega
  have bodyWf := checkBatch_wf record.budget
  have same : Same record.body
      (input.slice (block.offset + block.metadataLength) block.bodyLength) := by
    refine ⟨bodyWf, KBytes.wf_slice _ _ _ source inside, ?_⟩
    rw [record.bodyExact, KBytes.toList_slice _ _ _ source inside]
  have bodyBound : block.bodyLength ≤ limits.ipc.bodyBytes := by
    have := checkBatch_bodyBound record.budget
    simp only at this
    rw [record.bodyLength] at this
    exact this
  have layout' : record.metadata.Fits index.footer.fields
      (input.slice (block.offset + block.metadataLength) block.bodyLength).len := by
    rw [← same.len]; exact record.layout
  refine ⟨⟨record.metadata, _, layout'⟩, ?_, ?_, rfl⟩
  · have size : record.metadataSize = block.metadataLength - 8 := by
      have := record.metadataLength; omega
    simp only [Index.readBlock, bind, Except.bind, record.envelope, record.metadataRead]
    rw [ite_eq_right (by have := record.metadataLength; omega)]
    simp only [ite_false, ne_eq, not_true_eq_false]
    simp [readBody, Nat.add_mod, aligned, metadataAligned, bodyAligned,
      Nat.not_lt.mpr inside, validateBatch]
    rw [ite_eq_right (Nat.not_lt.mpr bodyBound)]
    simp only
    rw [dite_eq_left layout']
  · refine (decodeBatch_iff limits _ rows).mpr ⟨?_, ?_⟩
    · rw [← checkBatch_same same record.layout layout']; exact record.budget
    · obtain ⟨columns, columnsWire, rowsEq⟩ := record.wire
      exact ⟨columns, columnsWire_same same _ _ _ _ (inside_of_fits record.layout) columnsWire,
        rowsEq⟩

/-! ## All records and the whole file -/

theorem readBatches_of_records {limits : ObservationLimits} {input : KBytes}
    (index : Index input) :
    ∀ (blocks : List {block // block ∈ index.footer.blocks}) (batches : List (List Row)),
      _root_.Silmaril.Formats.Feather.V2.RecordsWire limits input index.footer.fields
        (blocks.map (·.val)) batches →
      ∃ frames, blocks.mapM (fun block => index.readBlock limits.ipc block.val block.property) =
          .ok frames ∧ frames.mapM (decodeBatch limits) = .ok batches ∧
        (frames.map (·.metadata.rowCount)).sum = (batches.map List.length).sum
  | [], [], _ => ⟨[], rfl, rfl, rfl⟩
  | block :: blocks, rows :: batches, .cons ⟨record⟩ rest => by
    obtain ⟨frame, hBlock, hDecode, _⟩ := readBlock_of_record index block.property record
    obtain ⟨frames, hBlocks, hDecodes, hSum⟩ := readBatches_of_records index blocks batches rest
    have shape := (BatchWire.shape ((decodeBatch_iff limits frame rows).mp hDecode).2).1
    refine ⟨frame :: frames, ?_, ?_, ?_⟩
    · simp [List.mapM_cons, hBlock, hBlocks, bind, Except.bind, pure, Except.pure]
    · simp [List.mapM_cons, hDecode, hDecodes, bind, Except.bind, pure, Except.pure]
    · simp only [List.map_cons, List.sum_cons, hSum, shape]
  | [], _ :: _, wire => nomatch wire
  | _ :: _, [], wire => nomatch wire

/-- Completeness of the uncompressed reader for the uncompressed relation, under
the aggregate row and cell budget that `readRows` checks and `Rel` omits. -/
theorem readRows_complete {limits : ObservationLimits} {input : KBytes}
    {table : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (rel : _root_.Silmaril.Formats.Feather.V2.Rel limits input table)
    (budget : Body.checkBudget limits table.fields.length table.rowCount = .ok ()) :
    FileReader.readRows limits input = .ok ⟨table.fields, table.batches⟩ := by
  obtain ⟨wire⟩ := rel
  obtain ⟨index, hIndex, hFooter, _⟩ := readIndex_of_wire wire
  have records : _root_.Silmaril.Formats.Feather.V2.RecordsWire limits input index.footer.fields
      (index.footer.blocks.attach.map (·.val)) table.batches := by
    rw [List.attach_map_subtype_val, hFooter]; exact wire.records
  obtain ⟨frames, hFrames, hDecodes, hSum⟩ :=
    readBatches_of_records index index.footer.blocks.attach table.batches records
  have fields : index.footer.fields = table.fields := by rw [hFooter, wire.fieldsExact]
  have budget' : Body.checkBudget limits table.fields.length
      (frames.map (·.metadata.rowCount)).sum = .ok () := by
    rw [hSum]; exact budget
  simp only [FileReader.readRows, Index.readBatches, bind, Except.bind, hIndex, hFrames,
    hDecodes, pure, Except.pure, fields, budget']

end Silmaril.Proofs.Formats.Feather.V2.Complete
