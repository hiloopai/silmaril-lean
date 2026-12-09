module

import SqliteCreate.Session.Input
import SqliteCreate.Session.LeafSnapshot
meta import SqliteCreate.Session.Input
meta import SqliteCreate.Session.LeafSnapshot

/-! Run with `tests/formats/sqlite-session-snapshot/run.sh`. The oracle
and exclusive scratch-file writes belong only to this regression. -/

open SqliteSession
open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.File
open Silmaril.Machine.SQLite.VirtualMachine.Writable (Row Rows)

private def edit (db : Database) (sql : String) : Except String Database := do
  (← frames sql).foldlM (init := db) fun state f => do
    let (next, _) ← execute state (← f.parse)
    return next

private abbrev Answer := List String × List Row

private def query (db : Database) (sql : String) : Except String (List Answer) := do
  (← frames sql).toList.mapM fun f => do
    let (_, .rows names rows) ← execute db (← f.parse) | throw "expected SELECT"
    return (names, rows)

private def expected : List Answer :=
  let lo := Value.integer Int64.minValue
  let hi := Value.integer Int64.maxValue
  [(["Id", "Id", "select", "score", "b"],
    [[hi, hi, .text "high", .null, .blob (.ofList [])],
     [.integer 1, .integer 1, .text "λ", .real (2.0 : Float).toBits, .blob (.ofList [0, 255])],
     [lo, lo, .text "low", .real (1.5 : Float).toBits, .null]]),
   (["select"], [[.text "λ"]]),
   (["rowid", "v"],
    [[.integer 1, .text "000123"], [.integer 2, .integer 7],
     [.integer 3, .real (7.0 : Float).toBits], [.integer 4, .blob (.ofList [0, 128])],
     [.integer 5, .null]])]

-- Runtime-admitted SQL that cannot be represented by the codec.
private def unsupported (sql : String) : Bool :=
  (edit {} sql).toOption.any fun db => (LeafSnapshot.encode { db }).toOption.isNone

#guard unsupported "CREATE TABLE t(v INTEGER)"
#guard unsupported "CREATE TABLE \"bad name\"(v ANY) STRICT"
#guard unsupported "CREATE TABLE t(\"a\"\"b\" ANY) STRICT"
#guard unsupported ("CREATE TABLE t(v TEXT) STRICT; INSERT INTO t VALUES('" ++
  String.ofList (List.replicate 480 'x') ++ "')")

-- Directly constructed sessions must not bypass either admission boundary.
private def one (rows : Rows) : Database :=
  { tables := [⟨"t", 2, [⟨"id", some "INTEGER", true, false⟩,
                         ⟨"r", some "REAL", false, true⟩], true⟩],
    nextRoot := 3, store := ({} : Database).store.set ⟨⟨0⟩, ⟨2⟩⟩ rows }

private def rejected (db : Database) : Bool := (LeafSnapshot.encode { db }).toOption.isNone

private def entry (n : Int) : Int × Row := (n, [.integer (Int64.ofInt n), .real 0])

#guard !rejected (one [entry 0])
#guard rejected { one [] with store := fun _ => none }
#guard rejected { one [] with nextRoot := 2 }
#guard rejected { one [] with tables := (one []).tables ++ (one []).tables }
#guard rejected (one [entry 0, entry 0])
#guard rejected (one [entry 2, entry 1])
#guard rejected (one [entry (2^63)])
#guard rejected (one [entry (-(2^63)-1)])
#guard rejected (one [(1, [.integer 1])])
#guard rejected (one [(1, [.null, .real 0])])
#guard rejected (one [(1, [.integer 2, .real 0])])
#guard rejected (one [(1, [.integer 1, .null])])
#guard rejected (one [(1, [.integer 1, .integer 2])])
#guard rejected (one [(1, [.integer 1, .real 0x7ff8000000000000])])
#guard (LeafSnapshot.decode (.ofList [])).toOption.isNone

-- Check the actual projected record before the codec substitutes the alias.
private def diskFields? : Option (Array Value) := do
  let bytes ← (LeafSnapshot.encode { db := one [entry (-7)] }).toOption
  let image ← Silmaril.Formats.Sqlite.File.parse? bytes
  let [cell] ← (LeafCatalog.readLeaf image 2).toOption | none
  guard (cell.key == -7)
  Silmaril.Formats.Sqlite.Record.decode? .utf8 cell.payload

#guard diskFields? == some #[.null, .integer 0]

private def check (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def load (dir : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (dir / (name ++ ".db"))⟩

private def emit (dir : System.FilePath) (name : String) (s : LeafSnapshot) : IO LeafSnapshot := do
  let bytes ← IO.ofExcept s.encode
  let reopened ← IO.ofExcept (LeafSnapshot.decode bytes)
  check (reopened.metadata == s.metadata) s!"{name}: lost metadata"
  IO.FS.withFile (dir / (name ++ ".db")) .writeNew fun h => h.write bytes.data
  return reopened

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk path
  let setup ← IO.FS.readFile (dir / "setup.sql")
  let selects ← IO.FS.readFile (dir / "query.sql")
  let native ← IO.ofExcept (LeafSnapshot.decode (← load dir "native"))
  let metadata := native.metadata
  let fresh ← IO.ofExcept (edit {} setup)
  let first :: rest := (← IO.ofExcept (frames setup)).toList | throw (IO.userError "empty setup")
  let gap ← IO.ofExcept (edit {} (first.sql ++ "CREATE TABLE gone(x TEXT) STRICT;" ++
    String.join (rest.map Frame.sql) ++ "DROP TABLE gone"))
  check (gap.tables.map (·.root) == [4, 2] && gap.nextRoot == 5) "missing logical root gap"
  check (rejected { gap with tables := gap.tables.reverse }) "accepted reversed catalog"
  let lean ← emit dir "lean" { db := fresh, metadata }
  let packed ← emit dir "packed" { db := gap, metadata }
  let repacked ← emit dir "repacked" native
  check (packed.db.tables.map (·.root) == [3, 2] && packed.db.nextRoot == 4) "incorrect fresh roots"
  for db in [fresh, gap, native.db, lean.db, packed.db, repacked.db] do
    check ((← IO.ofExcept (query db selects)) == expected) "typed SELECT mismatch"

  let spelling ← IO.ofExcept (LeafSnapshot.decode (← load dir "spelling"))
  let kept ← emit dir "preserved" spelling
  let stale := kept.sourceSql.set! 1 "CREATE TABLE \"Ints\"(\"n\" INTEGER NOT NULL) STRICT"
  check ((LeafSnapshot.encode { kept with sourceSql := stale }).toOption.isNone) "lost INT spelling"
  let db ← IO.ofExcept (edit kept.db ("DROP TABLE sample; CREATE TABLE sample(v TEXT) STRICT;" ++
    "INSERT INTO sample VALUES('new'); UPDATE Ints SET n=9 WHERE rowid=-7;"))
  let edited ← emit dir "edited" { kept with db }
  let rows ← IO.ofExcept (query edited.db "SELECT rowid,n FROM Ints ORDER BY rowid")
  check (rows == [(["rowid", "n"], [[.integer Int64.minValue, .integer 1],
    [.integer (-7), .integer 9], [.integer Int64.maxValue, .integer 3]])]) "lost hidden rowid"
  let wrong := kept.sourceSql.set! 1 "CREATE TABLE \"Ints\"(\"n\" REAL NOT NULL) STRICT"
  check ((LeafSnapshot.encode { kept with sourceSql := wrong }).toOption.isNone) "accepted stale DDL"

  let empty ← emit dir "empty" { db := ← IO.ofExcept (edit gap "DROP TABLE Items; DROP TABLE Bag") }
  check (empty.db.tables.isEmpty && empty.db.nextRoot == 2) "incorrect empty session"
  let shadow ← load dir "shadow"
  check (LeafCatalog.open? shadow).isSome "expected codec-admitted rowid shadow"
  check (LeafSnapshot.decode shadow).toOption.isNone "admitted rowid shadow"
  check (LeafSnapshot.decode (← load dir "ordinary")).toOption.isNone "admitted non-STRICT image"
  IO.println "Lean matched typed queries before and after reopening, including DROP and subsequent edits."
