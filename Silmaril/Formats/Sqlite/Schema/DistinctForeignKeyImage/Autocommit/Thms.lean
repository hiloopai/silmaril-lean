module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Autocommit.Defs
public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Autocommit.Thms

public section

namespace Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage

open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

/-- One complete NO ACTION declaration per child key, none on either parent.
Reordering by key preserves all source occurrences, including timing. -/
theorem Profile.catalog_order (a : Profile) :
    a.catalogOrder = [("c", a.decl .p), ("c", a.decl .q)] ∧
      a.catalogOrder.Perm a.declarations ∧
      Distinct.child.foreignKeys = [Distinct.key .p, Distinct.key .q] ∧ parent.foreignKeys = [] := by
  rcases a with ⟨_ | _, p, q⟩
  · exact ⟨rfl, .refl _, rfl, rfl⟩
  · exact ⟨rfl, .swap .., rfl, rfl⟩

theorem Profile.declared_edges (a : Profile) :
    a.declaredEdges? = some (Distinct.engine a.timing).edges := by
  rw [Profile.declaredEdges?, a.catalog_order.1]
  rfl

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Integrity.WholeImage.Snapshot file limits}

/-- The entire ordered engine list is recovered from this image's checked catalog. -/
theorem Bound.ordered_edges (b : Bound s) :
    (recognize? b.catalog.sources).bind Profile.declaredEdges? = some b.engine.edges := by
  rw [b.recognized]
  exact b.profile.declared_edges

/-- A clean image supplies the rows and every timed edge. Only local generation
and the autocommit connection conditions remain to be established. -/
theorem Bound.write_autocommit_iff (b : Bound s) (start t : Connection Distinct.Store)
    (op : Distinct.Op) (x : Distinct.Move start.current.db)
    (initial : start.current = { db := b.db }) (clean : b.db.snapshot.ForeignKeysValid)
    (on : start.enabled = true) (mode : start.force = false) (auto : start.tx = none)
    (generated : Distinct.generate start.current.db op = .ok x) :
    b.engine.write start op = .ok t ↔
      x.after.snapshot.ForeignKeysValid ∧ t = start.finish x.after := by
  rw [Distinct.catalog_iff b.profile.timing]
  exact b.engine.write_autocommit_iff start op t x on mode auto (by rw [initial])
    (by rw [initial]; exact (Distinct.catalog_iff _ _).mp clean) generated

end Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
