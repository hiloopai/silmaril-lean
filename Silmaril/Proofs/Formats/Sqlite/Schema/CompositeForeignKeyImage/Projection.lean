module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Defs
import Silmaril.Semantics.SQLite.Relational.Table.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage
open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

theorem coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1, k.idx.1] ∧
      (cells.map source?).Perm ((sources k.rev).map some) := by
  have all : cells.Perm [k.c.1, k.p.1, k.idx.1] := by
    rw [Option.some.inj (read.symm.trans s.forest.complete)]
    exact k.complete.map Prod.fst
  have hi : source? k.idx.1 = some (autoindex.name, none) := by
    unfold source? Cell.record
    rw [k.index.1]
    rfl
  refine ⟨all, ?_⟩
  have pairs := all.map source?
  rw [List.map_cons, List.map_cons, List.map_cons, hi] at pairs
  simpa only [source?, k.child.2.2.2, k.parent.2.2.2, List.map_nil, List.map_cons, sources] using pairs

theorem populations (b : Bound s) :
    ∃ cs ps, tableCells? b.catalog.c.2.assembly = some cs ∧
      tableCells? b.catalog.p.2.assembly = some ps ∧
      List.Forall₂ (fun cell row => row? false cell = some row) cs b.db.c.rows ∧
      List.Forall₂ (fun cell row => row? true cell = some row) ps b.db.p.rows := by
  have h := b.populated
  simp only [store?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cs, hc, cr, ac, ps, hp, pr, ap, c, vc, p, vp, same⟩ := h
  rw [← same, ← (CheckedTable.check_eq_some_iff cr c).mp vc,
    ← (CheckedTable.check_eq_some_iff pr p).mp vp]
  exact ⟨cs, ps, hc, hp, List.mapM_eq_some_iff_forall₂.mp ac, List.mapM_eq_some_iff_forall₂.mp ap⟩

theorem row_exact {par : Bool} {cell : Cell} {r : TableRow model (Composite.schema par)}
    (h : row? par cell = some r) :
    cell.rowid = r.rowId? ∧ ∃ x y, cell.fields = [some x, some y] ∧
      integer? x = some (Composite.values r).1 ∧ integer? y = some (Composite.values r).2 := by
  simp only [row?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨id, hi, h⟩ := h
  split at h
  · rename_i x y he
    simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine ⟨hi, x, y, he, ?_, ?_⟩
    · cases a <;> exact ha
    · cases b <;> exact hb
  · contradiction

theorem index_mismatch {k : Catalog s} {db : Composite.Store} {i : Integrity.Report.IndexData}
    (hc : catalog? s = some k) (hd : store? k = some db)
    (hi : Integrity.WholeImage.indexData? k.idx.2.assembly autoindex = some i)
    (bad : ¬ i.entries.Perm (db.p.rows.map parentEntry)) : inspect? s = none := by
  cases inspect? s with
  | none => rfl
  | some b =>
    have := Option.some.inj (hc.symm.trans b.collected)
    subst k
    have := Option.some.inj (hd.symm.trans b.populated)
    have := Option.some.inj (hi.symm.trans b.projected)
    subst db; subst i
    exact False.elim (bad b.exact)

theorem inspect_iff :
    (inspect? s).isSome = true ↔ Nonempty (Bound s) := by
  refine ⟨fun h => ⟨(inspect? s).get h⟩, ?_⟩
  rintro ⟨b⟩
  unfold inspect?
  split
  · rename_i h; rw [b.collected] at h; contradiction
  · rename_i k hk
    have := Option.some.inj (hk.symm.trans b.collected)
    subst k
    split
    · rename_i h; rw [b.populated] at h; contradiction
    · rename_i db hd
      have := Option.some.inj (hd.symm.trans b.populated)
      subst db
      split
      · rename_i h; rw [b.projected] at h; contradiction
      · rename_i idx hi
        have := Option.some.inj (hi.symm.trans b.projected)
        subst idx
        simp [b.ordered, b.exact]

end Silmaril.Proofs.Formats.Sqlite.Schema.CompositeForeignKeyImage
