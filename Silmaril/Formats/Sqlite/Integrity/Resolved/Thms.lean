module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
public import Silmaril.Formats.Sqlite.Schema.LeafCatalog.Thms
public import Silmaril.Formats.Sqlite.Schema.IndexMetadata.Thms
import Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved

public section
namespace Silmaril.Formats.Sqlite.Integrity.Resolved

open BTree.Wire.Tree (Limits)
open Silmaril.Formats.Sqlite.Schema
variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}
  {observations : List IndexMetadata.Observation}

/-- Every schema cell, interpretation, tree family, root and supplied index
record matches in order. Forest.complete ties these objects to page 1. -/
theorem Plan.coverage (a : Plan s observations) :
    List.Forall₂ (Matches a.schema) s.forest.objects a.entries :=
  Proofs.Formats.Sqlite.Integrity.Resolved.coverage a

theorem Plan.catalog (a : Plan s observations) :
    (WholeImage.tableCells? s.forest.schema.assembly).bind
        (fun cells => cells.mapM fun c => SchemaRow.ofRecord? c.record) =
      some (a.entries.map (·.object.row)) :=
  Proofs.Formats.Sqlite.Integrity.Resolved.catalog a

theorem table_columns (t : LeafCatalog.Binding) (i : Fin t.cols.length) :
    ((tableDef t).rowidAlias = some i.val ↔ (t.cols.get i).rowidAlias = true) ∧
    (i.val ∈ (tableDef t).integerAffinity ↔ integerColumn (t.cols.get i) = true) ∧
    (i.val ∈ (tableDef t).notNull ↔ (t.cols.get i).notNull = true) :=
  Proofs.Formats.Sqlite.Integrity.Resolved.table_columns t i

theorem Plan.interpretation_iff (a : Plan s observations) (sql : String) (d : Definition) :
    a.schema.interp sql = some d ↔
      ∃ e ∈ a.entries, e.object.row.sql = sql ∧ e.object.definition = d :=
  Proofs.Formats.Sqlite.Integrity.Resolved.interpretation_iff a sql d

theorem Plan.index_records (a : Plan s observations) :
    (indexRecords s).Perm (observations.map IndexMetadata.Observation.catalog) :=
  Proofs.Formats.Sqlite.Integrity.Resolved.index_records a

theorem reject_records (h : ¬ (indexRecords s).Perm (observations.map IndexMetadata.Observation.catalog)) :
    ∃ e, bind s observations = .error e := by
  cases bind s observations with
  | ok a => exact (h a.index_records).elim
  | error e => exact ⟨e, rfl⟩

theorem Plan.index_owner (a : Plan s observations) {i : Index} (h : .index i ∈ a.entries) :
    ∃ t, .table t ∈ a.entries ∧ t.row = i.owner.row ∧
      tableDef t = tableDef i.owner ∧ t.cols = i.owner.cols :=
  Proofs.Formats.Sqlite.Integrity.Resolved.index_owner a h

theorem Index.projection (i : Index) :
    i.row.sql = indexSQL i.binding ∧
    (indexDef i.binding).columns = i.binding.key.columns.map (·.value.val) ∧
    (indexDef i.binding).unique = (i.binding.origin.uniqueness == .unique) ∧
    IndexMetadata.describe i.owner.table i.binding.origin i.binding.root i.binding.key = i.observation :=
  ⟨i.canonical.2.2.2.2.2.2.2, rfl, rfl, i.binding.faithful⟩

theorem Plan.table_projection (a : Plan s observations) {t : LeafCatalog.Binding}
    (h : .table t ∈ a.entries) (r : Row) :
    a.schema.columnNames (tableDef t) = t.cols.map File.LeafCatalog.Column.name ∧
      a.schema.constraints (tableDef t) r = if fits t.cols r then some true else none :=
  Proofs.Formats.Sqlite.Integrity.Resolved.table_projection a h r

theorem Plan.check_eq_run (a : Plan s observations) (hr : WholeImage.read file limits = .ok s)
    (p : Profile) (b : Report.Budget) :
    a.check p b = WholeImage.run a.schema file p b limits := by
  unfold WholeImage.run WholeImage.scan
  rw [hr]
  rfl

theorem Plan.check_pass_iff (a : Plan s observations) (p : Profile) (b : Report.Budget) :
    a.check p b = .ok ⟨[], 0⟩ ↔ ∃ c, WholeImage.inspect a.schema s = .ok c ∧
      c.snapshot = s ∧ WholeImage.Logical p a.schema c.tables :=
  Proofs.Formats.Sqlite.Integrity.Resolved.check_pass_iff a p b

theorem pass_iff (file : Bytes) (observations : List IndexMetadata.Observation)
    (p : Profile) (b : Report.Budget) (limits : Limits) :
    run file observations p b limits = .ok ⟨[], 0⟩ ↔
      ∃ s, WholeImage.read file limits = .ok s ∧ ∃ a, bind s observations = .ok a ∧
        a.check p b = .ok ⟨[], 0⟩ :=
  Proofs.Formats.Sqlite.Integrity.Resolved.pass_iff file observations p b limits

theorem binding_stop {why : Refusal} (hr : WholeImage.read file limits = .ok s)
    (hb : bind s observations = .error why) (p : Profile) (b : Report.Budget) :
    run file observations p b limits = .error (.binding why) := by
  simp [run, hr, hb]

theorem read_stop {why : WholeImage.Stop} (hr : WholeImage.read file limits = .error why)
    (p : Profile) (b : Report.Budget) : run file observations p b limits = .error (.checker why) := by
  simp [run, hr]

end Silmaril.Formats.Sqlite.Integrity.Resolved
