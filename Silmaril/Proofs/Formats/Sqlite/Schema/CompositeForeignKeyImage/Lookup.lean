module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Comparison

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
open Integrity.WholeImage (Snapshot)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites
open Silmaril.Relational.ForeignKey (Relation)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

private theorem null_iff {par : Bool} (r : TableRow model (Composite.schema par)) (i : Fin 2) :
    model.isNull (r.get i) = true ↔ model.asRowId (r.get i) = none := by
  rcases admitted (r.get i) (r.cell i).property with h | ⟨v, h⟩ <;>
    rw [h] <;> simp [model, ValueModel.sqlValue, SqlValue.storageClass]

private theorem equal_iff (c : TableRow model Composite.child) (p : TableRow model Composite.parent)
    (i j : Fin 2) :
    c.get i = p.get j ↔ model.asRowId (c.get i) = model.asRowId (p.get j) := by
  rcases admitted (c.get i) (c.cell i).property with hc | ⟨v, hc⟩ <;>
    rcases admitted (p.get j) (p.cell j).property with hp | ⟨w, hp⟩ <;>
    rw [hc, hp] <;> simp [model, ValueModel.sqlValue]

private theorem exempt (rev : Bool) (c : TableRow model Composite.child) :
    (Composite.rel rev).Exempt c ↔ (Composite.values c).1 = none ∨ (Composite.values c).2 = none := by
  cases rev <;> simp [Relation.Exempt, Composite.rel, relation, Composite.pairs, Composite.values, null_iff]

private theorem witness (rev : Bool) (c : TableRow model Composite.child)
    (p : TableRow model Composite.parent)
    (x : (Composite.values c).1 ≠ none) (y : (Composite.values c).2 ≠ none) :
    (Composite.rel rev).Witness c p ↔ Composite.values p = indexOrder rev (Composite.values c) := by
  cases rev <;> simp [Relation.Witness, Composite.rel, relation, Composite.pairs, sem,
    indexOrder, Composite.values, Bool.eq_false_iff, null_iff, equal_iff, Prod.swap] at *
  all_goals grind

private theorem scalar_injective : Function.Injective scalar := by
  intro x y
  cases x <;> cases y <;> simp [scalar, Int64.toInt_inj]

theorem entry_inj (a b : Composite.Tuple) (i j : Int64) :
    entry a i = entry b j ↔ a = b ∧ i = j := by
  simp [entry, scalar_injective.eq_iff, Int64.toInt_inj, Prod.ext_iff, and_assoc]

theorem index_iff (b : Bound s) (k : Composite.Tuple) (id : Int64) :
    entry k id ∈ b.index.entries ↔
      ∃ p ∈ b.db.p.rows, Composite.values p = k ∧ p.rowId = id := by
  rw [b.exact.mem_iff, List.mem_map]
  constructor
  · rintro ⟨r, mem, h⟩
    exact ⟨r, mem, (entry_inj _ _ _ _).mp h⟩
  · rintro ⟨r, mem, h⟩
    exact ⟨r, mem, (entry_inj _ _ _ _).mpr h⟩

theorem satisfied_iff (b : Bound s) (c : TableRow model Composite.child) :
    (Composite.rel b.catalog.rev).Satisfied b.db.p.rows c ↔
      (Composite.values c).1 = none ∨ (Composite.values c).2 = none ∨
        ∃ id, entry (indexOrder b.catalog.rev (Composite.values c)) id ∈ b.index.entries := by
  rw [Relation.Satisfied, exempt]
  by_cases x : (Composite.values c).1 = none
  · simp [x]
  by_cases y : (Composite.values c).2 = none
  · simp [y]
  simp only [x, y, false_or, witness _ c _ x y, index_iff]
  constructor
  · rintro ⟨p, mem, matchKey⟩
    exact ⟨p.rowId, p, mem, matchKey, rfl⟩
  · rintro ⟨_, p, mem, matchKey, _⟩
    exact ⟨p, mem, matchKey⟩

end Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage
