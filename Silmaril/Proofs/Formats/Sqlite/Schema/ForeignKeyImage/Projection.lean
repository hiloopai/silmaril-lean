module

public import Silmaril.Formats.Sqlite.Schema.ForeignKeyImage.Defs
import Silmaril.Semantics.SQLite.Relational.Table.Thms
import Silmaril.Semantics.SQLite.Relational.Schema.ForeignKeySource.Thms
import Batteries.Data.List.Lemmas

public section

namespace Silmaril.Proofs.Formats.Sqlite.Schema.ForeignKeyImage

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.ForeignKeyImage
open Integrity (Cell SchemaRow)
open Integrity.WholeImage (Snapshot tableCells?)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey Resolved

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
variable {L M : Language} {schema : Resolved.Schema L} {other : Resolved.Schema M}

theorem inspect_iff :
    (inspect? s schema).isSome = true ↔ Nonempty (Bound s schema) := by
  refine ⟨fun h => ⟨(inspect? s schema).get h⟩, ?_⟩
  rintro ⟨b⟩
  have prepared := (BoundWrites.prepare_iff schema b.declarations).mpr ⟨b.ready⟩
  unfold inspect?
  split
  · rename_i hc
    rw [b.collected] at hc
    contradiction
  · rename_i k hc
    have := Option.some.inj (hc.symm.trans b.collected)
    subst k
    split
    · rename_i hd
      rw [b.recognized] at hd
      contradiction
    · rename_i ds hd
      have := Option.some.inj (hd.symm.trans b.recognized)
      subst ds
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp prepared
      simp only [hr, bind, Option.bind_some]
      split
      · rename_i hp
        rw [b.populated] at hp
        contradiction
      · rfl

theorem coverage (k : Catalog s) {cells : List Cell}
    (read : tableCells? s.forest.schema.assembly = some cells) :
    cells.Perm [k.c.1, k.p.1] ∧
      (cells.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)).Perm
        (k.sources.map some) := by
  have all : cells.Perm [k.c.1, k.p.1] := by
    rw [Option.some.inj (read.symm.trans s.forest.complete)]
    exact k.complete.map Prod.fst
  refine ⟨all, ?_⟩
  have pairs := all.map fun cell => (SchemaRow.ofRecord? cell.record).map fun r => (r.name, some r.sql)
  simpa only [List.map_cons, List.map_nil, k.child.2.2.2, k.parent.2.2.2,
    Option.map_some, Catalog.sources] using pairs

theorem populations (b : Bound s schema) :
    ∃ cs ps, tableCells? b.catalog.c.2.assembly = some cs ∧
      tableCells? b.catalog.p.2.assembly = some ps ∧
      List.Forall₂ (fun cell row => child? cell = some row) cs b.db.c.rows ∧
      List.Forall₂ (fun cell row => parent? cell = some row) ps b.db.p.rows := by
  have h := b.populated
  simp only [store?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨cs, hc, ps, hp, children, ac, parents, ap, c, vc, p, vp, same⟩ := h
  rw [← same, ← (CheckedTable.check_eq_some_iff children c).mp vc,
    ← (CheckedTable.check_eq_some_iff parents p).mp vp]
  exact ⟨cs, ps, hc, hp, List.mapM_eq_some_iff_forall₂.mp ac, List.mapM_eq_some_iff_forall₂.mp ap⟩

theorem unique (b : Bound s schema) (a : Bound s other) :
    b.ready.config = a.ready.config ∧ b.db = a.db := by
  have same := Option.some.inj (b.collected.symm.trans a.collected)
  have hb := (ForeignKeySource.ready_source b.ready b.recognized).1
  have ha := (ForeignKeySource.ready_source a.ready a.recognized).1
  have eq := ForeignKeySource.source_injective (hb.symm.trans ((congrArg Catalog.sources same).trans ha))
  exact ⟨congrArg (fun p => ({ policy := p } : IntegerWrites.Config)) eq,
    Option.some.inj (b.populated.symm.trans ((congrArg store? same).trans a.populated))⟩

end Silmaril.Proofs.Formats.Sqlite.Schema.ForeignKeyImage
