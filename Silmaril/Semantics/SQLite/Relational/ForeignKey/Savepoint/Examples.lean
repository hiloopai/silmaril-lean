module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Thms
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Thms
import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Savepoint.Defs
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.IntegerWrites.Composite.Generate

namespace Silmaril.SQLite.Relational.ForeignKey.Savepoint

-- At the end of a mixed trace, the write-only catalog lemmas apply
-- with an empty suffix. No additional writes or recount hypotheses.
open IntegerWrites in
example (cfg : Config) (s t u : Connection Store) (cmds : List (Command Op))
    (initial : Tracked (engine cfg).edges s.force s)
    (ok : run (engine cfg) s cmds = .ok t) (committed : t.commit = some u) :
    fk.holds u.current.db.snapshot.tables u.current.db.c = true := by
  have h := run_tracked (engine cfg) initial cmds ok
  exact commit_holds cfg t t [] u h.current h.enabled rfl committed

open IntegerWrites.Composite

example (cfg : Config) (s t u : Connection Store) (cmds : List (Command Op))
    (initial : Tracked (engine cfg).edges s.force s)
    (ok : run (engine cfg) s cmds = .ok t) (committed : t.commit = some u) (rev : Bool) (id : Nat) :
    diagnostics IntegerWrites.model IntegerWrites.sem (snapshot u.current.db) [] "c" u.current.db.c
      (explicit (fk rev)) id = some [] := by
  have h := run_tracked (engine cfg) initial cmds ok
  exact commit_clean cfg t t u [] h.current h.enabled rfl committed rev id

private def start : Connection Store := { enabled := true, force := true, current := { db := empty } }

private def cfg : Config := { passive := { deferred := true } }

/-- The same child lacks both witnesses. Deletion repairs both debts.
Rollback restores them and nested release still succeeds. -/
private def restored : Option (Counters × Bool) := do
  let tx ← start.beginTx
  let s ← (run (engine cfg) tx [
    .write (.insertChild 1 (some 2, some 1)), .save "a",
    .write (.changeChild 1 none), .rollbackTo "a", .release "a"]).toOption
  return (s.current.counters, s.commit.isSome)

#guard restored == some (⟨0, 1, 1⟩, false)

/-- A nested name shadows the outer one even with both kinds of debt.
Only the second release fails. Full rollback then discards the child. -/
private def retryRollback : Option (Failure × Nat × Bool) := do
  let e := engine cfg
  let s ← (advance e (start.save "root") (.write (.insertChild 1 (some 2, some 1)))).toOption
  let t ← (advance e (s.save "root") (.release "root")).toOption
  let result := advance e t (.release "root")
  let .error err := result | none
  let u ← (result.toOption.getD t).rollback
  return (err, u.current.db.c.rows.length, u.tx.isSome || u.force)

#guard retryRollback == some (.deferred, 0, false)

example : step (engine cfg) start (.save "a") = .error .outsideProfile := rfl
example : step (engine cfg) (start.save "a") (.release "a") = .error .outsideProfile := rfl
example (tx : Transaction Store) :
    step (engine cfg) { start with enabled := false, tx := some tx } (.save "a") =
      .error .outsideProfile := rfl

end Silmaril.SQLite.Relational.ForeignKey.Savepoint
