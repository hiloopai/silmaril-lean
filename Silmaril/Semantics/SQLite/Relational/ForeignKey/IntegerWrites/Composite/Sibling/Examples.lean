module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Thms

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Examples

private def ps := [row true 1 (some 1, some 2), row true 2 (some 2, some 1),
  row true 3 (some 3, some 3)]

private def cs := [row false 1 (some 1, some 2), row false 2 (some 2, some 1),
  row false 3 (some 3, some 3), row false 4 (none, some 1),
  row false 5 (some 1, some 2), row false 6 (some 2, none)]

public def fixture : Store := ⟨⟨cs, by decide +kernel⟩, ⟨ps, by decide +kernel⟩⟩

private theorem valid : Silmaril.Relational.ForeignKey.Valid edges fixture :=
  (Silmaril.Relational.ForeignKey.total_zero_iff _ _).mp (by decide +kernel)

private def ids (r : TableRow model child) : Int64 := r.rowId

private def matchesAt (id : Int64) (rev : Bool) : List Int64 :=
  (cs.filter (hit fixture id rev)).map ids

example : matchesAt 1 false = [1, 5] ∧ matchesAt 1 true = [2] := by decide +kernel

example : matchesAt 3 false = [3] ∧ matchesAt 3 true = [3] := by decide +kernel

private theorem survivors (id : Int64) (first : Bool) (expected : List Int64)
    (h : ((cs.filter fun c => !removed fixture id c).map ids) = expected) :
    ((schedule fixture id first (Nat.le_refl 1)).after.c.rows.map ids).Perm expected := by
  rw [← h]
  exact (sibling_cascade_exact fixture id first (Nat.le_refl 1)).2.map ids

example (first : Bool) :
    ((schedule fixture 1 first (Nat.le_refl 1)).after.c.rows.map ids).Perm [3, 4, 6] :=
  survivors 1 first _ (by decide +kernel)

example (first : Bool) :
    ((schedule fixture 3 first (Nat.le_refl 1)).after.c.rows.map ids).Perm [1, 2, 4, 5, 6] :=
  survivors 3 first _ (by decide +kernel)

example (first : Bool) :
    ((schedule fixture 99 first (Nat.le_refl 1)).after.c.rows.map ids).Perm [1, 2, 3, 4, 5, 6] :=
  survivors 99 first _ (by decide +kernel)

private def start : Connection Store :=
  { enabled := true, current := { db := fixture },
    tx := some { origin := fixture, outerName := none } }

example (id : Int64) (first : Bool) :
    let x := schedule fixture id first (Nat.le_refl 1)
    ∃ t, start.statement x.after (plan config x).events = some t ∧
      t.current.db = x.after ∧ t.tx = start.tx ∧
      Silmaril.Relational.ForeignKey.Valid edges t.current.db ∧
      t.current.counters.pending = 0 ∧ t.commit.isSome = true :=
  sibling_statement start id first (Nat.le_refl 1) rfl rfl rfl ⟨rfl, by decide +kernel⟩ valid

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Sibling.Examples
