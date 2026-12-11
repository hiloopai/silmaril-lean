module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Comparison

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites

/-- Local validity survives changing row order under this equality callback. -/
theorem perm_valid (t : TableSchema Affinity Unit) {xs ys : List (TableRow model t)}
    (h : t.TableValid model sem xs) (perm : xs.Perm ys) : t.TableValid model sem ys :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.perm_valid t h perm

theorem coherentKey (t : TableSchema Affinity Unit) (k : Key t.Index) : Coherent model sem t k :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.coherentKey t k

theorem admitted (v : SqlValue) (h : (DeclaredColumnType.strict .integer).accepts model v = true) :
    v = .null ∨ ∃ k, v = .integer k :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.admitted v h

theorem coherent : Coherent model sem parent parentKey :=
  coherentKey parent parentKey

theorem scalar_integer (a b : Int64) :
    compareChild (.strict .integer) none (.integer a) (.integer b) = some (decide (a = b)) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.scalar_integer a b

theorem agreesWith (refs : List (ForeignKey (Fin 1)))
    (cs : List (TableRow model (childWith refs))) (ps : List Parent) :
    comparisonsAgree (child := childWith refs) (parent := parent) sem [(0, 0)] cs ps = true :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.agreesWith refs cs ps

theorem agrees (cs : List Child) (ps : List Parent) :
    comparisonsAgree sem pairs cs ps = true :=
  agreesWith [fk] cs ps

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
