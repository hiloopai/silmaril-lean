module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Comparison

public section

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite

theorem resolved (rev : Bool) : resolve (explicit (fk rev)) parent [] = some (pairs rev) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.resolved rev

theorem scan (rev : Bool) : Scan (C := child) (P := parent) (pairs rev) :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.scan rev

theorem agrees (rev : Bool) (d : Store) : comparisonsAgree sem (pairs rev) d.c.rows d.p.rows = true :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.agrees rev d

theorem checked_count (rev : Bool) (d : Store) :
    checkedCount sem (pairs rev) d.c.rows d.p.rows = some ((rel rev).count d.c.rows d.p.rows) := by
  simp [checkedCount, agrees, rel]

theorem partial_null (rev : Bool) (c : TableRow model child) (ps : List (TableRow model parent))
    (h : c.get 0 = .null ∨ c.get 1 = .null) : (rel rev).Satisfied ps c :=
  Proofs.SQLite.Relational.ForeignKey.IntegerWrites.Composite.partial_null rev c ps h

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite
