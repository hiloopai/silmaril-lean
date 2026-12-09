module

public import Silmaril.Formats.Feather.V2.Lz4.Defs
import all Silmaril.Proofs.Formats.Feather.V2.Complete
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

public section

/-! Functionality of the Feather V2 BUFFER/LZ4_FRAME relation: for fixed
limits and input, the table is determined. -/

namespace Silmaril.Proofs.Formats.Feather.V2.Lz4Unique

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Proofs.Formats.Feather.V2.Complete (Same SameBuffers columnWire_same)

/-- Pointwise `Same` (well-formed, same bytes) on expanded buffers. -/
private def SameBytes : List Lz4Frame.Expanded → List Lz4Frame.Expanded → Prop
  | [], [] => True
  | buffer :: buffers, buffer' :: buffers' =>
    Same buffer.bytes buffer'.bytes ∧ SameBytes buffers buffers'
  | _, _ => False

private theorem sameBytes_of {buffers buffers' : List Lz4Frame.Expanded} :
    Lz4Frame.SameExpanded buffers buffers' →
      (∀ buffer ∈ buffers, buffer.bytes.wf = true) →
      (∀ buffer ∈ buffers', buffer.bytes.wf = true) → SameBytes buffers buffers' := by
  induction buffers generalizing buffers' with
  | nil => cases buffers' <;> simp [Lz4Frame.SameExpanded, SameBytes]
  | cons buffer buffers ih =>
    cases buffers' with
    | nil => simp [Lz4Frame.SameExpanded]
    | cons buffer' buffers' =>
      intro same wf wf'
      exact ⟨(⟨wf buffer List.mem_cons_self, wf' buffer' List.mem_cons_self, same.2.1⟩ :
          Same buffer.bytes buffer'.bytes),
        ih same.2.2 (fun b m => wf b (List.mem_cons_of_mem _ m))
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

private theorem columnWire_unique {node : FieldNode} {physical physical' : Body.ColumnBuffers}
    {column column' : Column} (same : SameBuffers physical physical')
    (wire : Body.ColumnWire node physical column) (wire' : Body.ColumnWire node physical' column') :
    column = column' := by
  have moved := columnWire_same same wire
  exact Except.ok.inj (((Body.readColumn_iff _ _ _).mpr moved).symm.trans
    ((Body.readColumn_iff _ _ _).mpr wire'))

private theorem columnsWire_unique :
    ∀ {fields : List Field} {nodes : List FieldNode} {buffers buffers' : List Lz4Frame.Expanded}
      {columns columns' : List Column}, SameBytes buffers buffers' →
      ColumnsWireUsing Lz4Frame.Expanded.bytes fields nodes buffers columns →
      ColumnsWireUsing Lz4Frame.Expanded.bytes fields nodes buffers' columns' →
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

theorem recordWire_unique {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits} {input : KBytes}
    {fields : List Field}
    {block : FileBlock} {rows rows' : List Row}
    (record : _root_.Silmaril.Formats.Feather.V2.Lz4.RecordWire limits input fields block rows)
    (record' : _root_.Silmaril.Formats.Feather.V2.Lz4.RecordWire limits input fields block rows') :
    rows = rows' := by
  have sizes : record.metadataSize = record'.metadataSize := by
    have h := record.envelope.symm.trans record'.envelope
    simp only [Except.ok.injEq, Envelope.metadata.injEq] at h
    exact h
  have metadata : record.metadata = record'.metadata := by
    have h := record.metadataRead
    rw [sizes, record'.metadataRead] at h
    exact (Except.ok.inj h).symm
  have bodies : record.body ≈ record'.body := record.bodyExact.trans record'.bodyExact.symm
  have codec' := record'.codec
  rw [← metadata] at codec'
  have same := sameBytes_of (Lz4Frame.BodyWire.unique record.codec codec' bodies)
    (fun buffer member => ((record.codec.exact buffer member).1).2.1)
    (fun buffer member => ((codec'.exact buffer member).1).2.1)
  have columnsWire' := record'.columnsWire
  rw [← metadata] at columnsWire'
  rw [record.rowsExact, record'.rowsExact, ← metadata,
    columnsWire_unique same record.columnsWire columnsWire']

theorem recordsWire_unique {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits} {input : KBytes}
    {fields : List Field} :
    ∀ {blocks : List FileBlock} {batches batches' : List (List Row)},
      _root_.Silmaril.Formats.Feather.V2.Lz4.RecordsWire limits input fields blocks batches →
      _root_.Silmaril.Formats.Feather.V2.Lz4.RecordsWire limits input fields blocks batches' →
      batches = batches'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons ⟨record⟩ rest, .cons ⟨record'⟩ rest' => by
    rw [recordWire_unique record record', recordsWire_unique rest rest']

theorem rel_unique {limits : _root_.Silmaril.Formats.Feather.V2.Lz4.Limits} {input : KBytes}
    {table table' : _root_.Silmaril.Formats.Feather.V2.AbstractTable}
    (rel : _root_.Silmaril.Formats.Feather.V2.Lz4.Rel limits input table)
    (rel' : _root_.Silmaril.Formats.Feather.V2.Lz4.Rel limits input table') :
    table = table' := by
  obtain ⟨wire⟩ := rel
  obtain ⟨wire'⟩ := rel'
  have spans : wire.span = wire'.span := Except.ok.inj (wire.footerSpan.symm.trans wire'.footerSpan)
  have footers : wire.footer = wire'.footer := by
    have h := wire.footerRead
    rw [spans, wire'.footerRead] at h
    exact (Except.ok.inj h).symm
  have records' := wire'.records
  rw [← footers] at records'
  have batches := recordsWire_unique wire.records records'
  cases table; cases table'
  simp only [_root_.Silmaril.Formats.Feather.V2.AbstractTable.mk.injEq]
  exact ⟨wire.fieldsExact.trans (footers ▸ wire'.fieldsExact.symm), batches⟩

end Silmaril.Proofs.Formats.Feather.V2.Lz4Unique
