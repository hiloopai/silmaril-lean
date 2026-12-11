module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites (model sem Tables TableEdit pick_miss)
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
open Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling

private theorem erase_miss {T : TableSchema Affinity Unit} (d : CheckedTable model sem T)
    (test : TableRow model T → Bool) (miss : ∀ r ∈ d.rows, test r = false) :
    TableEdit.eraseWhere d test = TableEdit.keep d := by
  rw [TableEdit.eraseWhere, (pick_miss _ _).mpr miss]

theorem schedule_absent (d : Store) (id : Int64) (first : Bool) {depth : Nat}
    (room : 1 ≤ depth) (miss : ∀ p ∈ d.p.rows, target id p = false) :
    (schedule d id first room).after = d := by
  have noHit (rev) (c) : hit d id rev c = false := by
    apply List.any_eq_false.mpr
    intro p mem
    simp [miss p mem]
  have keep (rev : Bool) := erase_miss d.c (hit d id rev) (fun c _ => noHit rev c)
  change Tables.mk
    (TableEdit.eraseWhere (TableEdit.eraseWhere d.c (hit d id first)).after (hit d id (!first))).after
    (TableEdit.eraseWhere d.p (target id)).after = d
  rw [erase_miss d.p _ miss, keep first]
  change Tables.mk (TableEdit.eraseWhere d.c (hit d id (!first))).after d.p = d
  rw [keep (!first)]
  rfl

end Silmaril.Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling
