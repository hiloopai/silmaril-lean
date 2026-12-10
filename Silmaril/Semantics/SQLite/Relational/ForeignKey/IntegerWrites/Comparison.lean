module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Comparison

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

theorem coherent : Coherent model sem parent parentKey :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.coherent

theorem scalar_integer (a b : Int64) :
    compareChild (.strict .integer) none (.integer a) (.integer b) = some (decide (a = b)) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.scalar_integer a b

theorem agrees (cs : List Child) (ps : List Parent) :
    comparisonsAgree sem pairs cs ps = true :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.agrees cs ps

theorem exclusive (cs : List Child) (ps : List Parent) (p : Parent)
    (valid : parent.TableValid model sem (p :: ps)) :
    Silmaril.Relational.ForeignKey.Exclusive rel cs ps p :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.exclusive cs ps p valid

theorem lookup : fk.resolveParent parent = some pairs := by decide

theorem resolved : resolve (explicit fk) parent [] = some pairs := by decide

theorem checked_count (d : Store) :
    checkedCount sem pairs d.c.rows d.p.rows = some (rel.count d.c.rows d.p.rows) := by
  simp [checkedCount, agrees, rel]

theorem catalog_satisfied (d : Store) :
    fk.holds d.snapshot.tables d.c = true ↔ rel.Holds d.c.rows d.p.rows :=
  catalog_holds_iff _ d.c d.p fk pairs (by simp [Store.snapshot, fk]) lookup

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites
