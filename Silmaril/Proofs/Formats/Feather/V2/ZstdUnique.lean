module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms

public section

/-! Functionality of the Feather V2 BUFFER/ZSTD relation: for fixed limits
and input, the table is determined. -/

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdUnique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Proofs.Formats.Feather.V2.Complete (Same SameBuffers columnWire_same)

/-- Pointwise `Same` (well-formed, same bytes) on expanded buffers. -/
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

private theorem columnWire_unique {node : FieldNode} {physical physical' : Body.ColumnBuffers}
    {column column' : Column} (same : SameBuffers physical physical')
    (wire : Body.ColumnWire node physical column) (wire' : Body.ColumnWire node physical' column') :
    column = column' :=
  Except.ok.inj (((Body.readColumn_iff _ _ _).mpr (columnWire_same same wire)).symm.trans
    ((Body.readColumn_iff _ _ _).mpr wire'))

private theorem columnsWire_unique :
    ∀ {fields : List Field} {nodes : List FieldNode} {buffers buffers' : List ExpandedBuffer}
      {columns columns' : List Column}, SameBytes buffers buffers' →
      ColumnsWireUsing ExpandedBuffer.bytes fields nodes buffers columns →
      ColumnsWireUsing ExpandedBuffer.bytes fields nodes buffers' columns' →
      columns = columns'
  | [], [], [], [], [], [], _, _, _ => rfl
  | field :: fields, node :: nodes, buffers, buffers', column :: columns, column' :: columns',
      same, wire, wire' => by
    obtain ⟨physical, rest, next, columnWire, restWire⟩ := wire
    obtain ⟨physical₂, rest₂, next₂, columnWire₂, restWire₂⟩ := wire'
    obtain ⟨physical', rest', next', sameBuffers, sameRest⟩ := nextColumn_same same next
    rw [next'] at next₂
    simp only [Option.some.injEq, Prod.mk.injEq] at next₂
    obtain ⟨rfl, rfl⟩ := next₂
    rw [columnWire_unique sameBuffers columnWire columnWire₂,
      columnsWire_unique sameRest restWire restWire₂]
  | [], [], [], _ :: _, _, _, same, _, _ => same.elim
  | [], [], _ :: _, [], _, _, same, _, _ => same.elim
  | [], [], _ :: _, _ :: _, _, _, _, wire, _ => wire.elim
  | [], [], [], [], _ :: _, _, _, wire, _ => wire.elim
  | [], [], [], [], [], _ :: _, _, _, wire' => wire'.elim
  | [], _ :: _, _, _, _, _, _, wire, _ => wire.elim
  | _ :: _, [], _, _, _, _, _, wire, _ => wire.elim
  | _ :: _, _ :: _, _, _, [], _, _, wire, _ => wire.elim
  | _ :: _, _ :: _, _, _, _ :: _, [], _, _, wire' => wire'.elim

/-- For the same schema, record and body bytes, a batch witness fixes the
fields, the metadata and the columns. The expanded buffers agree by contents. -/
theorem batch_unique {limits : BodyCompression.Limits} {schema record body : KBytes}
    {observed observed' : Observed} (batch : BatchWire limits schema record body observed)
    (batch' : BatchWire limits schema record body observed') :
    observed.fields = observed'.fields ∧ observed.metadata = observed'.metadata ∧
      observed.columns = observed'.columns := by
  have fields : observed.fields = observed'.fields :=
    Except.ok.inj (batch.schemaExact.symm.trans batch'.schemaExact)
  have metadata : observed.metadata = observed'.metadata := by
    have h := batch.metadataExact
    rw [fields, batch'.metadataExact] at h
    exact (Except.ok.inj h).symm
  have descriptors : observed.buffers.map (·.plan.wire) = observed'.buffers.map (·.plan.wire) := by
    rw [batch.descriptorsExact, batch'.descriptorsExact, metadata]
  obtain ⟨_, contents⟩ := BufferWire.list_unique descriptors
    batch.exact batch'.exact
  have same := sameBytes_of contents (fun buffer member => (batch.exact buffer member).2.1)
    (fun buffer member => (batch'.exact buffer member).2.1)
  have columns' := batch'.columnsExact
  rw [← fields, ← metadata] at columns'
  exact ⟨fields, metadata, columnsWire_unique same batch.columnsExact columns'⟩

theorem recordWire_unique {limits : _root_.Silmaril.Formats.Feather.V2.Zstd.Limits}
    {input : KBytes} {schemaSize : Nat} {fields : List Field} {block : FileBlock}
    {rows rows' : List Row}
    (record : _root_.Silmaril.Formats.Feather.V2.Zstd.RecordWire limits input schemaSize fields
      block rows)
    (record' : _root_.Silmaril.Formats.Feather.V2.Zstd.RecordWire limits input schemaSize fields
      block rows') : rows = rows' := by
  have sizes : record.metadataSize = record'.metadataSize := by
    have h := record.envelope.symm.trans record'.envelope
    simp only [Except.ok.injEq, Envelope.metadata.injEq] at h
    exact h
  have batch' := record'.batch
  rw [← sizes] at batch'
  obtain ⟨_, metadata, columns⟩ := batch_unique record.batch batch'
  rw [record.rowsExact, record'.rowsExact, metadata, columns]

theorem recordsWire_unique {limits : _root_.Silmaril.Formats.Feather.V2.Zstd.Limits}
    {input : KBytes} {schemaSize : Nat} {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches batches' : List (List Row)},
      _root_.Silmaril.Formats.Feather.V2.Zstd.RecordsWire limits input schemaSize fields blocks
        batches →
      _root_.Silmaril.Formats.Feather.V2.Zstd.RecordsWire limits input schemaSize fields blocks
        batches' →
      batches = batches'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons ⟨record⟩ rest, .cons ⟨record'⟩ rest' => by
    rw [recordWire_unique record record', recordsWire_unique rest rest']

theorem rel_unique {limits : _root_.Silmaril.Formats.Feather.V2.Zstd.Limits} {input : KBytes}
    {table table' : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (rel : _root_.Silmaril.Formats.Feather.V2.Zstd.Rel limits input table)
    (rel' : _root_.Silmaril.Formats.Feather.V2.Zstd.Rel limits input table') :
    table = table' := by
  obtain ⟨wire⟩ := rel
  obtain ⟨wire'⟩ := rel'
  have spans : wire.span = wire'.span :=
    Except.ok.inj (wire.footerSpan.symm.trans wire'.footerSpan)
  have footers : wire.footer = wire'.footer := by
    have h := wire.footerRead
    rw [spans, wire'.footerRead] at h
    exact (Except.ok.inj h).symm
  have schemas : wire.schema.size = wire'.schema.size := by
    have h := wire.schema.envelope.symm.trans wire'.schema.envelope
    simp only [Except.ok.injEq, Envelope.metadata.injEq] at h
    exact h
  have records' := wire'.records
  rw [← footers, ← schemas] at records'
  have batches := recordsWire_unique wire.records records'
  cases table; cases table'
  simp only [_root_.Silmaril.Formats.Feather.V2.AbstractTable.mk.injEq]
  exact ⟨wire.fieldsExact.trans (footers ▸ wire'.fieldsExact.symm), batches⟩

end Silmaril.Proofs.Formats.Feather.V2.ZstdUnique
