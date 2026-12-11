module
public import Silmaril.Formats.Sqlite.Integrity.Resolved.Defs
import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved
open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity
open Silmaril.Formats.Sqlite.Integrity.Resolved Silmaril.Formats.Sqlite.Schema
open BTree.Wire.Tree (Limits)
variable {file : Bytes} {limits : Limits} {s : WholeImage.Snapshot file limits}
  {observations : List IndexMetadata.Observation}

private theorem slot_matches {image : File.Image} {schema : Report.Schema}
    {p : Cell × WholeImage.ReadTree image limits} {e : Entry}
    (h : actual schema p = e.expected) : Matches schema p e := by
  have ho := congrArg Slot.object h
  change objectOf? schema.interp p.1 = some e.object at ho
  simp [objectOf?, Option.bind_eq_some_iff] at ho
  obtain ⟨row, hr, d, hd, he⟩ := ho
  have e1 := congrArg Object.row he
  have e2 := congrArg Object.definition he
  change row = e.object.row at e1
  change d = e.object.definition at e2
  subst row
  subst d
  refine ⟨hr, hd, congrArg Slot.root h, congrArg Slot.family h, ?_⟩
  intro o ho
  have hc := congrArg Slot.indexRecord h
  simp only [actual, Entry.expected] at hc
  change e.observation? = some o at ho
  rw [ho] at hc
  split at hc
  · exact Option.some.inj hc
  · contradiction

private theorem slots {image : File.Image} (schema : Report.Schema)
    (xs : List (Cell × WholeImage.ReadTree image limits)) (es : List Entry)
    (h : xs.map (actual schema) = es.map Entry.expected) :
    List.Forall₂ (Matches schema) xs es := by
  induction xs generalizing es with
  | nil => cases es <;> simp_all
  | cons x xs ih =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨head, tail⟩ := List.cons.inj h
      exact .cons (slot_matches head) (ih _ tail)

theorem coverage (a : Plan s observations) :
    List.Forall₂ (Matches a.schema) s.forest.objects a.entries :=
  slots _ _ _ a.covers

private theorem decode_rows {image : File.Image} {schema : Report.Schema}
    {xs : List (Cell × WholeImage.ReadTree image limits)} {es : List Entry}
    (h : List.Forall₂ (Matches schema) xs es) :
    (xs.map Prod.fst).mapM (fun c => SchemaRow.ofRecord? c.record) = some (es.map (·.object.row)) := by
  induction h with
  | nil => rfl
  | cons head _ ih => simp [List.mapM_cons, head.1, ih]

theorem catalog (a : Plan s observations) :
    (WholeImage.tableCells? s.forest.schema.assembly).bind
        (fun cells => cells.mapM fun c => SchemaRow.ofRecord? c.record) =
      some (a.entries.map (·.object.row)) := by
  rw [s.forest.complete]
  exact decode_rows (coverage a)

private theorem positions_iff (cols : List File.LeafCatalog.Column) (f : File.LeafCatalog.Column → Bool)
    (i : Fin cols.length) : i.val ∈ positions cols f ↔ f (cols.get i) = true := by
  simp [positions, List.mem_filterMap, Prod.exists, List.mk_mem_zipIdx_iff_getElem?]

theorem table_columns (t : LeafCatalog.Binding) (i : Fin t.cols.length) :
    ((tableDef t).rowidAlias = some i.val ↔ (t.cols.get i).rowidAlias = true) ∧
    (i.val ∈ (tableDef t).integerAffinity ↔ integerColumn (t.cols.get i) = true) ∧
    (i.val ∈ (tableDef t).notNull ↔ (t.cols.get i).notNull = true) := by
  refine ⟨?_, positions_iff .., positions_iff ..⟩
  rw [t.flags]
  simp [tableDef, Option.map_eq_some_iff, ← Fin.ext_iff]

theorem index_records (a : Plan s observations) :
    (indexRecords s).Perm (observations.map IndexMetadata.Observation.catalog) := by
  have h := congrArg (List.filterMap Slot.indexRecord) a.covers
  have eq : indexRecords s = (a.entries.filterMap Entry.observation?).map (·.catalog) := by
    simpa [indexRecords, List.filterMap_map, List.map_filterMap, actual, Entry.expected,
      Function.comp_def] using h
  rw [eq]
  exact a.supplied.map _

theorem interpretation_iff (a : Plan s observations) (sql : String) (d : Definition) :
    a.schema.interp sql = some d ↔
      ∃ e ∈ a.entries, e.object.row.sql = sql ∧ e.object.definition = d := by
  constructor
  · intro h
    simp only [Plan.schema, schemaOf, Option.map_eq_some_iff] at h
    obtain ⟨e, he, hd⟩ := h
    have same := List.find?_some he
    exact ⟨e, List.mem_of_find?_eq_some he, beq_iff_eq.mp same, hd⟩
  · rintro ⟨e, he, rfl, rfl⟩
    have hm : e.expected ∈ s.forest.objects.map (actual a.schema) := by
      rw [Plan.schema, a.covers]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨p, _, hp⟩ := List.mem_map.mp hm
    exact (slot_matches hp).2.1

theorem index_owner (a : Plan s observations) {i : Index} (h : .index i ∈ a.entries) :
    ∃ t, .table t ∈ a.entries ∧ t.row = i.owner.row ∧
      tableDef t = tableDef i.owner ∧ t.cols = i.owner.cols := by
  obtain ⟨t, ht, eq⟩ := List.mem_map.mp (a.linked _ h)
  obtain ⟨e, he, eqt⟩ := List.mem_filterMap.mp ht
  cases e <;> simp [Entry.table?] at eqt
  subst t
  exact ⟨_, he, by simpa [ownerKey] using eq⟩

theorem table_projection (a : Plan s observations) {t : LeafCatalog.Binding}
    (h : .table t ∈ a.entries) (r : Row) :
    a.schema.columnNames (tableDef t) = t.cols.map File.LeafCatalog.Column.name ∧
      a.schema.constraints (tableDef t) r = if fits t.cols r then some true else none := by
  have hc : columns? a.entries (tableDef t) = some t.cols := a.linked _ h
  cases hf : fits t.cols r <;> simp [Plan.schema, schemaOf, guard, hc, hf]

theorem inspect_same (a : Plan s observations) {c : WholeImage.Checked a.schema file limits}
    (h : WholeImage.inspect a.schema s = .ok c) : c.snapshot = s := by
  unfold WholeImage.inspect at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · rw [← Except.ok.inj h]
  · contradiction

theorem check_pass_iff (a : Plan s observations) (p : Profile) (b : Report.Budget) :
    a.check p b = .ok ⟨[], 0⟩ ↔ ∃ c, WholeImage.inspect a.schema s = .ok c ∧
      c.snapshot = s ∧ WholeImage.Logical p a.schema c.tables := by
  unfold Plan.check
  cases h : WholeImage.inspect a.schema s with
  | error e => simp [Except.map]
  | ok c => simp [Except.map, WholeImage.Checked.view_pass, inspect_same a h]

theorem pass_iff (file : Bytes) (observations : List IndexMetadata.Observation)
    (p : Profile) (b : Report.Budget) (limits : Limits) :
    run file observations p b limits = .ok ⟨[], 0⟩ ↔
      ∃ s, WholeImage.read file limits = .ok s ∧ ∃ a, Resolved.bind s observations = .ok a ∧
        a.check p b = .ok ⟨[], 0⟩ := by
  unfold run
  cases WholeImage.read file limits with
  | error e => simp
  | ok s =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases Resolved.bind s observations with
    | error e => simp
    | ok a => cases h : a.check p b <;> simp [Except.mapError, h]

end Silmaril.Proofs.Formats.Sqlite.Integrity.Resolved
