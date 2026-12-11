module

public import Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage.Defs
import Silmaril.Semantics.SQLite.Relational.Table.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.DistinctForeignKeyImage
open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

theorem coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1, k.q.1] ∧
      (cells.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)).Perm
        (k.sources.map some) := by
  have all : cells.Perm [k.c.1, k.p.1, k.q.1] := by
    rw [Option.some.inj (read.symm.trans s.forest.complete)]
    exact k.complete.map Prod.fst
  refine ⟨all, ?_⟩
  have pairs := all.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)
  simpa only [List.map_cons, List.map_nil, k.child.2.2.2, k.pNamed.2.2.2, k.qNamed.2.2.2,
    Option.map_some, Catalog.sources] using pairs

theorem populations (b : Bound s) :
    (∃ cs, tableCells? b.catalog.c.2.assembly = some cs ∧
      List.Forall₂ (fun cell row => child? cell = some row) cs b.db.c.rows) ∧
    ∀ n, ∃ ps, tableCells? (b.catalog.target n).2.assembly = some ps ∧
      List.Forall₂ (fun cell row => ForeignKeyImage.parent? cell = some row) ps (b.db.atParent n).rows := by
  have h := b.populated
  simp only [store?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cs, hc, cr, ac, ps, hp, pr, ap, qs, hq, qr, aq, c, vc, p, vp, q, vq, same⟩ := h
  rw [← same]
  rw [(CheckedTable.check_eq_some_iff cr c).mp vc] at ac
  rw [(CheckedTable.check_eq_some_iff pr p).mp vp] at ap
  rw [(CheckedTable.check_eq_some_iff qr q).mp vq] at aq
  refine ⟨⟨cs, hc, List.mapM_eq_some_iff_forall₂.mp ac⟩, ?_⟩
  intro n
  cases n
  · exact ⟨ps, hp, List.mapM_eq_some_iff_forall₂.mp ap⟩
  · exact ⟨qs, hq, List.mapM_eq_some_iff_forall₂.mp aq⟩

theorem inspect_iff :
    (inspect? s).isSome = true ↔
      ∃ k a db, catalog? s = some k ∧ recognize? k.sources = some a ∧ store? k = some db := by
  constructor
  · intro h
    let b := (inspect? s).get h
    exact ⟨_, _, _, b.collected, b.recognized, b.populated⟩
  · rintro ⟨k, a, db, hc, ha, hd⟩
    unfold inspect?
    split
    · rename_i h; rw [hc] at h; contradiction
    · rename_i k' hk
      have := Option.some.inj (hk.symm.trans hc)
      subst k'
      split
      · rename_i h; rw [ha] at h; contradiction
      · split
        · rename_i h; rw [hd] at h; contradiction
        · rfl

end Silmaril.Proofs.Formats.Sqlite.Schema.DistinctForeignKeyImage
