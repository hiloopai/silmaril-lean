module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Omega

public section

/-! Completeness of the Feather V2 BUFFER/LZ4_FRAME reader for its relation,
under one rope-representation assumption on each record body. -/

namespace Silmaril.Proofs.Formats.Feather.V2.Lz4Complete

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Proofs.Formats.Feather.V2.Complete (Same SameBuffers columnWire_same blocksFit_bound)

/-! ## Moving a body relation to another rope with the same bytes -/

theorem lengthPrefix_transfer {body body' : KBytes} (hb : body.wf = true) (hb' : body'.wf = true)
    (same : body ≈ body') {wire : Buffer} {mode : LengthPrefix}
    (wired : mode.Wire body wire) : mode.Wire body' wire := by
  have word := KBytes.readLE_congr hb hb' same wire.offset 8
  cases mode <;> simp only [LengthPrefix.Wire] at wired ⊢ <;> (try rw [word] at wired) <;>
    exact wired

theorem bufferWire_transfer {limits : Lz4Frame.Limits} {body body' : KBytes}
    (hb : body.wf = true) (hb' : body'.wf = true) (same : body ≈ body')
    {buffer : Lz4Frame.Expanded} (wire : Lz4Frame.BufferWire limits body buffer) :
    Lz4Frame.BufferWire limits body' buffer := by
  obtain ⟨prefixWire, wf, len, content⟩ := wire
  have sameList : body.toList = body'.toList := same
  refine ⟨lengthPrefix_transfer hb hb' same prefixWire, wf, len, ?_⟩
  rw [← sameList]; exact content

theorem bodyWire_transfer {limits : Lz4Frame.Limits} {declared : Nat} {body body' : KBytes}
    {wires : List Buffer} {buffers : List Lz4Frame.Expanded} (hb' : body'.wf = true)
    (same : body ≈ body') (wire : Lz4Frame.BodyWire limits declared body wires buffers) :
    Lz4Frame.BodyWire limits declared body' wires buffers := by
  have lens := KBytes.len_eq_of_equiv wire.source hb' same
  exact ⟨hb', lens ▸ wire.extent, lens ▸ wire.aligned, lens ▸ wire.bodyBound, wire.countBound,
    lens ▸ wire.layout, wire.descriptors, wire.compressedBound, wire.expandedBound,
    fun buffer member => ⟨bufferWire_transfer wire.source hb' same (wire.exact buffer member).1,
      (wire.exact buffer member).2⟩⟩

/-! ## Moving columns to buffers with the same bytes -/

private def SameBytes : List Lz4Frame.Expanded → List Lz4Frame.Expanded → Prop
  | [], [] => True
  | buffer :: buffers, buffer' :: buffers' =>
    Same buffer.bytes buffer'.bytes ∧ SameBytes buffers buffers'
  | _, _ => False

private theorem sameBytes_of :
    ∀ {buffers buffers' : List Lz4Frame.Expanded},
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

private theorem nextColumn_same {type : FieldType} {buffers buffers' rest : List Lz4Frame.Expanded}
    {physical : Body.ColumnBuffers} (same : SameBytes buffers buffers')
    (next : nextColumnUsing Lz4Frame.Expanded.bytes type buffers = some (physical, rest)) :
    ∃ physical' rest', nextColumnUsing Lz4Frame.Expanded.bytes type buffers' =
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
    ∀ {fields : List Field} {nodes : List FieldNode} {buffers buffers' : List Lz4Frame.Expanded}
      {columns : List Column}, SameBytes buffers buffers' →
      ColumnsWireUsing Lz4Frame.Expanded.bytes fields nodes buffers columns →
      ColumnsWireUsing Lz4Frame.Expanded.bytes fields nodes buffers' columns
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

/-! ## The index and the records -/

theorem readIndex_of_wire {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits} {input : KBytes}
    {table : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (wire : _root_.Silmaril.Formats.Feather.V2.Lz4.WholeWire limits input table) :
    ∃ index : Index input, readIndex limits.observation.ipc input = .ok index ∧
      index.footer = wire.footer := by
  obtain ⟨message, hMessage, hHeader, hBodyLength⟩ := wire.schema.message
  have bound := blocksFit_bound wire.footerBlocks
  refine ⟨⟨wire.span, wire.footer, 16 + wire.schema.size, wire.footerBlocks⟩, ?_, rfl⟩
  simp only [readIndex, bind, Except.bind, wire.footerSpan, wire.footerRead, wire.schema.envelope,
    hMessage, hHeader, hBodyLength, wire.schemaMatches, wire.eos]
  rw [ite_eq_right (by omega)]
  simp [wire.footerBlocks, pure, Except.pure]

theorem ensure_true {condition : Prop} [Decidable condition]
    {error : _root_.Silmaril.Formats.Feather.V2.Lz4.RecordError} (holds : condition) :
    _root_.Silmaril.Formats.Feather.V2.Lz4.ensure condition error = .ok () := by
  simp [_root_.Silmaril.Formats.Feather.V2.Lz4.ensure, holds]

/-- A record of the relation is read with the same rows, if the input is
well formed and the record-body slice passes the rope guard. -/
theorem readRecord_complete {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits}
    {input : KBytes} {fields : List Field} {block : FileBlock} {rows : List Row}
    (source : input.wf = true)
    (extent : block.offset + block.metadataLength + block.bodyLength ≤ input.len)
    (compact : BodyCompression.Internal.compactSource 32
      (input.slice (block.offset + block.metadataLength) block.bodyLength) = true)
    (record : _root_.Silmaril.Formats.Feather.V2.Lz4.RecordWire limits input fields block rows) :
    _root_.Silmaril.Formats.Feather.V2.Lz4.readRecord limits input fields block = .ok rows := by
  have bodyWf := record.codec.source
  have sliceWf := KBytes.wf_slice _ _ _ source extent
  have sliceLen := KBytes.len_slice input (block.offset + block.metadataLength) block.bodyLength
  have same : record.body ≈ input.slice (block.offset + block.metadataLength) block.bodyLength := by
    show record.body.toList = _
    rw [record.bodyExact, KBytes.toList_slice _ _ _ source extent]
  have bodyWire := bodyWire_transfer sliceWf same record.codec
  obtain ⟨out, hOut, _, contents, wfs⟩ := Lz4Frame.readBody_complete bodyWire compact
  have sameOut := sameBytes_of contents.symm (fun b m => ((record.codec.exact b m).1).2.1) wfs
  have columns := Internal.readColumnsUsing_complete 0 (columns_transfer
    (by
      -- `SameBytes` in the other direction.
      exact sameOut) record.columnsWire)
  have layout : record.metadata.batch.Fits fields
      (input.slice (block.offset + block.metadataLength) block.bodyLength).len := by
    rw [sliceLen, ← record.bodySize]; exact record.layout
  have size : _root_.Silmaril.Formats.Feather.V2.Lz4.metadataSize limits.observation.ipc input
      block.offset = .ok record.metadataSize := by
    simp [_root_.Silmaril.Formats.Feather.V2.Lz4.metadataSize, record.envelope]
  rw [record.bodyLength] at hOut
  simp only [_root_.Silmaril.Formats.Feather.V2.Lz4.readRecord, size, bind, Except.bind,
    ensure_true record.metadataLength, record.metadataRead, Except.mapError,
    ensure_true extent, ensure_true layout, record.budget,
    record.bodyLength, hOut, columns, pure, Except.pure, record.rowsExact,
    ensure_true (show True from trivial)]

theorem readRecords_complete {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits}
    {input : KBytes} {fields : List Field} (source : input.wf = true)
    (inside : FileBlock → Prop)
    (extent : ∀ block, inside block →
      block.offset + block.metadataLength + block.bodyLength ≤ input.len)
    (compact : ∀ block, inside block → BodyCompression.Internal.compactSource 32
      (input.slice (block.offset + block.metadataLength) block.bodyLength) = true) :
    ∀ {blocks : List FileBlock} {batches : List (List Row)} (ordinal : Nat),
      (∀ block ∈ blocks, inside block) →
      _root_.Silmaril.Formats.Feather.V2.Lz4.RecordsWire limits input fields blocks batches →
      _root_.Silmaril.Formats.Feather.V2.Lz4.readRecords limits input fields ordinal blocks =
        .ok batches
  | _, _, _, _, .nil => rfl
  | block :: blocks, rows :: batches, ordinal, members, .cons ⟨record⟩ rest => by
    have member := members block List.mem_cons_self
    have head := readRecord_complete source (extent block member) (compact block member) record
    have tail := readRecords_complete source inside extent compact (ordinal + 1)
      (fun b m => members b (List.mem_cons_of_mem _ m)) rest
    simp only [_root_.Silmaril.Formats.Feather.V2.Lz4.readRecords, head, tail, Except.mapError,
      bind, Except.bind, pure, Except.pure]

/-- Completeness of the BUFFER/LZ4_FRAME file reader: every witness of the
relation is read successfully with the same table, if each indexed record
body slice passes the reader's rope guard `compactSource 32`. -/
theorem readFile_complete {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits}
    {input : KBytes} {table : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (wire : _root_.Silmaril.Formats.Feather.V2.Lz4.WholeWire limits input table)
    (compact : ∀ block ∈ wire.footer.blocks, BodyCompression.Internal.compactSource 32
      (input.slice (block.offset + block.metadataLength) block.bodyLength) = true) :
    _root_.Silmaril.Formats.Feather.V2.Lz4.readFile limits input = .ok table := by
  obtain ⟨index, hIndex, hFooter⟩ := readIndex_of_wire wire
  have source := wire.span.source
  have spanExtent := wire.span.extent
  have extent : ∀ block ∈ wire.footer.blocks,
      block.offset + block.metadataLength + block.bodyLength ≤ input.len := by
    intro block member
    obtain ⟨_, _, _, _, _, ending⟩ := BlocksFit.block_range wire.footerBlocks member
    simp only [FileBlock.endOffset] at ending
    omega
  have records := readRecords_complete (limits := limits) (fields := wire.footer.fields) source
    (· ∈ wire.footer.blocks) extent compact 0 (fun _ m => m) wire.records
  simp only [_root_.Silmaril.Formats.Feather.V2.Lz4.readFile, hIndex, Except.mapError, bind,
    Except.bind, hFooter, records, pure, Except.pure]
  rw [← wire.fieldsExact]

end Silmaril.Proofs.Formats.Feather.V2.Lz4Complete
