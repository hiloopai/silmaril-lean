module

import SqliteSession.Core
meta import SqliteSession.Core

/-! Replay without IO. Run after `lake --wfail build +SqliteSession.Core` with
`lake env lean -DautoImplicit=false -DwarningAsError=true tests/formats/sqlite-shell/SqliteSessionCore.lean`. -/

open SqliteSession SqliteSession.Core

private inductive Event where
  | publish (roots : List Nat)
  | control (sql : String)
  | schema (sql : String)
  | changed (sql : String) (n : Nat)
  | rows (sql : String) (columns : List String) (rows : List (List Silmaril.Formats.Sqlite.Value))
  | error (sql message : String)
  deriving BEq

private def observe (sql : String) : Response → Event
  | .ok none => .control sql
  | .ok (some .schema) => .schema sql
  | .ok (some (.changed n)) => .changed sql n
  | .ok (some (.rows cols rows)) => .rows sql cols rows
  | .error message => .error sql message

private def replay (input : String) (failFirst := false) (profile := memory)
    (initial : Database := {}) : Option (Bool × Array Event) := do
  let batch ← (frames input).toOption
  let persist := fun db => show StateM (Array Event) (Except Nat Unit) from do
    let first := !(← get).any (fun e => e matches .publish _)
    modify (·.push (.publish (db.tables.map (·.root))))
    return if first && failFirst then .error 7 else .ok ()
  return (runBatch profile initial batch persist (fun n => s!"rejected {n}")
    (fun sql response => modify (·.push (observe sql response)))).run #[]

-- Failed COMMIT keeps the pending row and mark. The successful retry cannot
-- clear the batch failure. Only COMMIT may publish this transaction.
#guard replay "BEGIN; CREATE TABLE t(x INTEGER); INSERT INTO t VALUES(4); SAVEPOINT s;
    COMMIT; /* pending */ SELECT x FROM t; RELEASE s; COMMIT;" true == some (true, #[
  .control "BEGIN;", .schema "CREATE TABLE t(x INTEGER);",
  .changed "INSERT INTO t VALUES(4);" 1, .control "SAVEPOINT s;",
  .publish [2], .error "COMMIT;" "rejected 7",
  .rows "/* pending */ SELECT x FROM t;" ["x"] [[.integer 4]],
  .control "RELEASE s;", .publish [2], .control "COMMIT;"])

-- Rollback discards the first table but reserves its logical root. EOF
-- neither publishes the pending DROP nor emits an extra response.
#guard replay "SAVEPOINT s; CREATE TABLE a(x INTEGER); ROLLBACK TO s; RELEASE s;
    CREATE TABLE b(x INTEGER); BEGIN; DROP TABLE b;" == some (false, #[
  .control "SAVEPOINT s;", .schema "CREATE TABLE a(x INTEGER);", .control "ROLLBACK TO s;",
  .control "RELEASE s;", .publish [3], .schema "CREATE TABLE b(x INTEGER);",
  .control "BEGIN;", .schema "DROP TABLE b;"])
#guard replay "" == some (false, #[])

-- Give staging a visible failure. Reads, missed edits and clean COMMIT
-- must all bypass it. The failed insert must leave the table empty.
private def noStage : Profile Database := { memory with stage := fun _ _ _ => .error "staged" }

private def cleanReplay : Option (Bool × Array Event) := do
  let (db, _) ← (execute {} (.create "t" [⟨"x", .integer, false, false⟩] false)).toOption
  replay "BEGIN; DELETE FROM t WHERE rowid=1; COMMIT; INSERT INTO t VALUES(1); SELECT * FROM t;"
    false noStage db

#guard cleanReplay == some (true, #[
  .control "BEGIN;", .changed "DELETE FROM t WHERE rowid=1;" 0, .control "COMMIT;",
  .error "INSERT INTO t VALUES(1);" "staged", .rows "SELECT * FROM t;" ["x"] []])

-- An unacknowledged autocommit CREATE installs neither the table nor its root.
#guard replay "CREATE TABLE t(x INTEGER); CREATE TABLE t(x INTEGER);" true == some (true, #[
  .publish [2], .error "CREATE TABLE t(x INTEGER);" "rejected 7",
  .publish [2], .schema "CREATE TABLE t(x INTEGER);"])

-- A malformed file opener must not expose the following edit to autocommit.
#guard match replay "BEGIN junk; CREATE TABLE t(x INTEGER);" false
    { memory with stopOnBadOpener := true } with
  | some (true, #[.error "BEGIN junk;" _]) => true
  | _ => false
