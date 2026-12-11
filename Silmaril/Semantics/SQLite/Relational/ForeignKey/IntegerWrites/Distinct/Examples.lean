module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Thms
import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Distinct.Defs

namespace Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct

-- The existing tracked commit gate covers the entire named catalog.
example (timing : Timing) (s : Connection Store) (force : Bool) (origin : Store)
    (outer : Option String) (h : Savepoint.Live (engine timing).edges force origin outer s) :
    s.commit.isSome = true ↔ s.current.db.snapshot.ForeignKeysValid :=
  (Savepoint.commit_iff h).trans (catalog_iff timing _).symm

private def repair : Option (Int × Int × Bool) := do
  let e := engine fun _ => true
  let init : Connection Store := { enabled := true, current := { db := empty } }
  let tx ← init.beginTx
  let s ← (e.write tx (.insertChild 1 (some 7))).toOption
  let op := Op.parent "p" (.insert 7)
  let x ← (generate s.current.db op).toOption
  let t ← (e.write s op).toOption
  return (x.delta .p, x.delta .q, t.commit.isSome)

#guard repair == some (-1, 0, false)

-- A hidden rowid spelling is not the declared alias.
example : resolve (explicit { key .q with parentColumns := ⟨"rowid", []⟩ }) parent [] = none := by decide

end Silmaril.SQLite.Relational.ForeignKey.IntegerWrites.Distinct
