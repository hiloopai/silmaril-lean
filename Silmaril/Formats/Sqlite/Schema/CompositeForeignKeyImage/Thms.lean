module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Comparison
import Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.Projection
import Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.Lookup

public section

namespace Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage

open Integrity (Cell)
open Integrity.WholeImage (Snapshot tableCells? rootOf? indexKey?)
open BTree.Wire.Tree (assembleImage)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Silmaril.Relational.ForeignKey (Relation)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

theorem inspect_iff : (inspect? s).isSome = true ↔ Nonempty (Bound s) :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.inspect_iff

theorem wrong_count (h : s.forest.objects.length ≠ 3) : inspect? s = none := by
  cases inspect? s with
  | none => rfl
  | some b => exact False.elim (h b.catalog.complete.length_eq)

theorem index_mismatch {k : Catalog s} {db : Composite.Store} {i : Integrity.Report.IndexData}
    (hc : catalog? s = some k) (hd : store? k = some db)
    (hi : Integrity.WholeImage.indexData? k.idx.2.assembly autoindex = some i)
    (bad : ¬ i.entries.Perm (db.p.rows.map parentEntry)) : inspect? s = none :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.index_mismatch hc hd hi bad

theorem Catalog.provenance (k : Catalog s) :
    File.parse? file = some s.free.image ∧
      assembleImage s.free.image 1 limits = .ok s.forest.schema.assembly ∧
      ∀ obj ∈ [k.c, k.p, k.idx], rootOf? obj.1 = some obj.2.assembly.root ∧
        assembleImage s.free.image obj.2.assembly.root limits = .ok obj.2.assembly :=
  ⟨s.parsed, s.forest.schemaRoot ▸ s.forest.schema.read,
    fun obj h => ⟨s.forest.roots obj (k.complete.mem_iff.mpr h), obj.2.read⟩⟩

theorem Catalog.coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1, k.idx.1] ∧
      (cells.map source?).Perm ((sources k.rev).map some) :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.coverage k read

theorem sources_injective : Function.Injective sources := by
  intro x y
  cases x <;> cases y <;> decide

/-- The ordered FK pairs use child order. The actual backing key retains
parent order even for the reversed reference. -/
theorem Catalog.positions (k : Catalog s) :
    resolve (explicit (Composite.fk k.rev)) Composite.parent [] = some (Composite.pairs k.rev) ∧
      (Composite.pairs k.rev).map (fun ij => (Composite.child.name ij.1, Composite.parent.name ij.2)) =
        (if k.rev then [("x", "b"), ("y", "a")] else [("x", "a"), ("y", "b")]) ∧
      autoindex.columns = Composite.key.columns.map Fin.val := by
  refine ⟨Composite.resolved _, ?_, rfl⟩
  cases k.rev <;> rfl

theorem row_exact {par : Bool} {cell : Cell} {r : TableRow model (Composite.schema par)}
    (h : row? par cell = some r) :
    cell.rowid = r.rowId? ∧ ∃ x y, cell.fields = [some x, some y] ∧
      integer? x = some (Composite.values r).1 ∧ integer? y = some (Composite.values r).2 :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.row_exact h

variable (b : Bound s)

theorem Bound.unique (other : Bound s) :
    b.catalog = other.catalog ∧ b.db = other.db ∧ b.index = other.index := by
  have h := Option.some.inj (b.collected.symm.trans other.collected)
  exact ⟨h, Option.some.inj (b.populated.symm.trans (h.symm ▸ other.populated)),
    Option.some.inj (b.projected.symm.trans (h.symm ▸ other.projected))⟩

theorem Bound.populations :
    ∃ cs ps, tableCells? b.catalog.c.2.assembly = some cs ∧
      tableCells? b.catalog.p.2.assembly = some ps ∧
      List.Forall₂ (fun cell row => row? false cell = some row) cs b.db.c.rows ∧
      List.Forall₂ (fun cell row => row? true cell = some row) ps b.db.p.rows :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.populations b

/-- Every physical index record contributes once, including interior
records. The permutation retains duplicate NULL keys and their rowids. -/
theorem Bound.index_binding :
    List.Forall₂ (fun e k => indexKey? autoindex e = some k)
      b.catalog.idx.2.assembly.entries b.index.entries ∧
      b.index.entries.Pairwise (· < ·) ∧ b.index.entries.Perm (b.db.p.rows.map parentEntry) :=
  ⟨Integrity.WholeImage.index_projection b.projected, b.ordered, b.exact⟩

theorem Bound.index_iff (k : Composite.Tuple) (id : Int64) :
    entry k id ∈ b.index.entries ↔
      ∃ p ∈ b.db.p.rows, Composite.values p = k ∧ p.rowId = id :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.index_iff b k id

/-- One index entry must witness both positions of a non-exempt child. -/
theorem Bound.satisfied_iff (c : TableRow model Composite.child) :
    (Composite.rel b.catalog.rev).Satisfied b.db.p.rows c ↔
      (Composite.values c).1 = none ∨ (Composite.values c).2 = none ∨
        ∃ id, entry (indexOrder b.catalog.rev (Composite.values c)) id ∈ b.index.entries :=
  Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage.satisfied_iff b c

theorem Bound.any_null (c : TableRow model Composite.child) (h : c.get 0 = .null ∨ c.get 1 = .null) :
    (Composite.rel b.catalog.rev).Satisfied b.db.p.rows c :=
  Composite.partial_null b.catalog.rev c b.db.p.rows h

theorem Bound.violation_iff (id : Int64) :
    id ∈ b.violations ↔ ∃ c ∈ b.db.c.rows,
      ¬ (Composite.rel b.catalog.rev).Satisfied b.db.p.rows c ∧ childId c = id := by
  unfold Bound.violations
  rw [List.mem_map]
  simp only [Relation.mem_violations, and_assoc]

theorem Bound.pass_iff :
    b.violations = [] ↔ (Composite.rel b.catalog.rev).Holds b.db.c.rows b.db.p.rows := by
  rw [← Relation.count_zero_iff]
  simp [Bound.violations, Relation.count]

theorem Bound.diagnostics_eq :
    diagnostics model sem (Composite.snapshot b.db) [] "c" b.db.c
      (explicit (Composite.fk b.catalog.rev)) 0 =
      some (b.violations.map fun id => Diagnostic.mk "c" (some id) "p" 0) := by
  have hp : (Composite.snapshot b.db).tables (explicit (Composite.fk b.catalog.rev)).parentTable =
      some ⟨Composite.parent, b.db.p⟩ := rfl
  simp only [diagnostics, hp, List.filterMap_nil, Bound.violations, List.map_map]
  cases b.catalog.rev <;> rfl

theorem Bound.scalar_count :
    checkedCount sem (Composite.pairs b.catalog.rev) b.db.c.rows b.db.p.rows = some b.violations.length := by
  rw [Composite.checked_count]
  simp [Bound.violations, Relation.count]

end Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
