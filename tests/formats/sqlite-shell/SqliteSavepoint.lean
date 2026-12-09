module

import Silmaril.Machine.SQLite.Session.Savepoint.Defs
import Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs
meta import Silmaril.Machine.SQLite.Session.Savepoint.Defs
meta import Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs

/-! Standalone regression using the repository's x86-64 SQLite oracle.
From the repository root run

```sh
lake --wfail build Silmaril.Machine.SQLite.Session.Savepoint.Thms Silmaril.Formats.Sqlite.File.WriteProfile.Checked.Defs
oracle="$PWD/corpus/elf/sqlite/x86_64"
(cd "$oracle" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
ln -s "$oracle/libsqlite3.so" "$tmp/libsqlite3.so.0"
LD_LIBRARY_PATH="$tmp" lake env lean -DautoImplicit=false -DwarningAsError=true \
  --run tests/formats/sqlite-shell/SqliteSavepoint.lean "$oracle/sqlite3"
rm "$tmp/libsqlite3.so.0" && rmdir "$tmp"
```
-/

open Silmaril.Machine.SQLite.Session.Savepoint
open Silmaril.Formats.Sqlite.WriteProfile (Snapshot)

private abbrev Session := State Snapshot

private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError label)

private def ids (db : Snapshot) : String :=
  String.intercalate "," (db.orderedRows.map fun row => toString row.id.toInt)

/-- All VALUES tuples belong to a single statement. A duplicate can fail
after earlier tuples have already changed the candidate. -/
private def insert (s : Session) (keys : List Int64) : Except String (Plan Snapshot) := do
  let (plan, _) ← s.statement fun db => do
    let mut next := db
    for key in keys do
      match next.insert key key with
      | .ok edited => next := edited.snapshot
      | .error .duplicateRowid => throw "UNIQUE constraint failed: sample.id"
      | .error e => throw (reprStr e)
    return (next, ())
  return plan

private structure Trial where
  sql : String
  run : Session → Except String (Plan Snapshot)
  persist : Bool := false
  reference : Option Silmaril.Formats.Sqlite.WriteProfile.Command := none

private def beginTx : Trial :=
  ⟨"BEGIN", (·.control (.transaction (.begin .deferred))), false, some .begin⟩

private def commit (dirty := false) : Trial :=
  ⟨"COMMIT", (·.control (.transaction .commit)), dirty, some .commit⟩

private def rollback : Trial :=
  ⟨"ROLLBACK", (·.control (.transaction .rollback)), false, some .rollback⟩

private def save (name : String) : Trial :=
  { sql := s!"SAVEPOINT '{name}'", run := (·.control (.savepoint name)) }

private def undo (name : String) : Trial :=
  { sql := s!"ROLLBACK TO '{name}'", run := (·.control (.rollbackTo name)) }

private def release (name : String) (dirty := false) : Trial :=
  { sql := s!"RELEASE '{name}'", run := (·.control (.release name)), persist := dirty }

private def add (keys : List Int64) (autocommit := false) : Trial :=
  let values := keys.map fun k => s!"({k.toInt},{k.toInt})"
  { sql := "INSERT INTO sample VALUES " ++ String.intercalate "," values,
    run := (insert · keys), persist := autocommit }

private def trials : List Trial := [
  add [1] true, add [2, 1], commit, rollback,
  -- A shadows a until the inner mark is released.
  beginTx, add [2], save "a", add [3], save "A", add [4], save "child", add [5],
  undo "a", release "child", undo "A", add [6, 1], add [6], release "a",
  undo "A", release "a", beginTx, commit true,
  -- An outer RELEASE commits even with a live descendant.
  save "outer", beginTx, save "inner", add [3], release "outer" true, undo "inner",
  -- Inner RELEASE never shields its writes from a full rollback.
  beginTx, save "x", add [4], save "y", add [5], release "x", undo "y", rollback,
  save "root", add [4], save "z", commit true, release "root",
  save "root", add [5], rollback, undo "root",
  -- No surviving write means no persistence, even after a dirty descendant.
  beginTx, save "", add [5], undo "", commit,
  save "Ä", add [5], undo "ä", undo "Ä", release "Ä"
]

open Silmaril.Formats.Sqlite in
private def compareProfile (t : Trial) (before after : Session) (success : Bool) : IO Unit := do
  if let some cmd := t.reference then
    let pending := if before.active then some before.visible else none
    let expected := WriteProfile.step ⟨before.committed, pending⟩ cmd
    check ("WriteProfile disagreement on " ++ t.sql)
      (success == expected.result.isOk && after.active == expected.state.pending.isSome &&
       after.visible.readTable.entries == expected.state.visible.readTable.entries &&
       after.committed.readTable.entries == expected.state.committed.readTable.entries)

/-- Compare each statement's rows and errors with the pinned shell, and
check the exact persistence calls, including their snapshot arguments. -/
private def differential (sqlite : String) : IO Unit := do
  let mut s : Session := { committed := .empty }
  let mut script := ".bail off\nCREATE TABLE sample(id INTEGER PRIMARY KEY, amount INTEGER NOT NULL) STRICT;\n"
  let mut rows := ""
  let mut errors := ""
  for (t, i) in trials.zipIdx do
    let before := s
    let result := t.run before
    let calls ← IO.mkRef ([] : List String)
    match result with
    | .error e => errors := errors ++ s!"Error near line {3 + 2*i}: {e}\n"
    | .ok plan =>
      let accepted ← plan.publish fun db => do
        calls.modify (ids db :: ·)
        pure (.ok () : Except String Unit)
      s ← IO.ofExcept accepted
    check ("unexpected persistence on " ++ t.sql)
      ((← calls.get) == if t.persist then [ids s.visible] else [])
    compareProfile t before s result.isOk
    script := script ++ t.sql ++ ";\nSELECT group_concat(id) FROM (SELECT id FROM sample ORDER BY id);\n"
    rows := rows ++ ids s.visible ++ "\n"
  let oracle ← IO.Process.output
    { cmd := sqlite, args := #["-init", "/dev/null", "-batch", "-noheader", ":memory:"] } (some script)
  check s!"row mismatch\nLean\n{rows}SQLite\n{oracle.stdout}" (rows == oracle.stdout)
  check s!"diagnostic mismatch\nLean\n{errors}SQLite\n{oracle.stderr}"
    (errors == oracle.stderr && oracle.exitCode == 1)
  IO.println s!"SQLite agreed on all {trials.length} statement observations"

open Silmaril.Formats.Sqlite.WriteProfile in
private def persist (path : System.FilePath) (db : Snapshot) : IO (Except Image.Checked.Error Unit) := do
  match Image.Checked.encode db with
  | .error e => return .error e
  | .ok bytes =>
    IO.FS.writeBinFile path bytes.data
    return .ok ()

/-- Reject an oversized image before opening the file. The caller can
roll back to an inner checkpoint and retry the same outer release. -/
private def retry (sqlite : String) (path : System.FilePath) : IO Unit := do
  let mut s : Session := { committed := .empty }
  for t in [add [1], save "outer", add [2], save "fits"] do
    let p ← IO.ofExcept (t.run s)
    s ← IO.ofExcept ((← p.publish (persist path)).mapError reprStr)
  let original ← IO.FS.readBinFile path
  let large ← IO.ofExcept (insert s ((List.range 100).map (fun n => Int64.ofNat (n + 3))))
  s ← IO.ofExcept ((← large.publish (persist path)).mapError reprStr)
  for t in [commit, release "outer"] do
    let p ← IO.ofExcept (t.run s)
    match ← p.publish (persist path) with
    | .error (.encode (.tablePage .pageFull)) => pure ()
    | _ => throw (IO.userError ("expected pageFull on " ++ t.sql))
    check "failed commit changed the image" ((← IO.FS.readBinFile path) == original)
    check "failed commit lost live edits" (s.active && s.visible.rows.length == 102)
  for t in [undo "fits", release "outer"] do
    let p ← IO.ofExcept (t.run s)
    s ← IO.ofExcept ((← p.publish (persist path)).mapError reprStr)
  check "retry lost edits or left transaction active" (!s.active && ids s.committed == "1,2")
  let some table := Silmaril.Formats.Sqlite.TableLeaf.open? ⟨← IO.FS.readBinFile path⟩
    | throw (IO.userError "failed to reopen image")
  check "reopened image differs from commit" (table.entries == s.committed.readTable.entries)
  let oracle ← IO.Process.output { cmd := sqlite, args := #["-init", "/dev/null", "-batch",
    "-readonly", path.toString, "PRAGMA integrity_check; SELECT * FROM sample ORDER BY id;"] }
  check "SQLite integrity check or committed rows differ"
    (oracle.exitCode == 0 && oracle.stderr.isEmpty && oracle.stdout == "ok\n1|1\n2|2\n")
  IO.println "Checked image rejection, rollback, retry and reopen passed"

public def main (args : List String) : IO Unit := do
  let [sqlite] := args | throw (IO.userError "expected the path to the SQLite 3.54.1 oracle")
  differential sqlite
  IO.FS.withTempDir fun dir => retry sqlite (dir / "sample.sqlite")
