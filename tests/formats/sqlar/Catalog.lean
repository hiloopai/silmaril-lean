module

public meta import Silmaril.Formats.Sqlite.Sqlar.Native.Image

open Silmaril.Formats.Sqlite.Sqlar

private meta def names (a : Archive) : String :=
  String.join (a.map fun m => m.name ++ "\n")

/-- The caller supplies the pinned shell and a fresh temporary database path. -/
public meta def main (args : List String) : IO Unit := do
  let [sqlite, path] := args | throw (IO.userError "expected sqlite and database path")
  let sql := fun (stmt : String) => IO.Process.run { cmd := sqlite, args := #[path, stmt] }
  let image : IO Silmaril.Formats.Bytes := do return ⟨← IO.FS.readBinFile path⟩
  -- The SQLAR table and its autoindex each count as one catalog row.
  discard <| sql ("PRAGMA page_size=512; BEGIN;" ++
    "CREATE TABLE sqlar(name TEXT PRIMARY KEY, mode INT, mtime INT, sz INT, data BLOB);" ++
    "INSERT INTO sqlar VALUES('a',33188,0,1,x'41'),('z',33188,0,0,x'');" ++
    String.join ((List.range 1022).map fun i => s!"CREATE TABLE t{i}(x);") ++ "COMMIT;")
  let expected ← sql ".ar -t"
  let atLimit ← image
  unless expected == "a\nz\n" && (Native.read? atLimit).map names == some expected &&
      (Native.readWithCatalogLimit? 1023 atLimit).isNone do
    throw (IO.userError "catalog boundary mismatch")
  discard <| sql "CREATE TABLE extra(x)"
  let above ← image
  unless (← sql "SELECT count(*) FROM sqlite_schema") == "1025\n" &&
      (← sql ".ar -t") == expected && (Native.read? above).isNone &&
      (Native.readWithCatalogLimit? 1025 above).map names == some expected do
    throw (IO.userError "catalog budget mismatch")
  let cli ← IO.Process.output {
    cmd := ".lake/build/bin/sqlar-lean", args := #["--native", "-l", path] }
  unless cli.exitCode == 1 && cli.stdout.isEmpty && !cli.stderr.isEmpty do
    throw (IO.userError "native CLI accepted or partially listed an oversized catalog")
  -- A disallowed last object must still invalidate an otherwise complete listing.
  discard <| sql "CREATE INDEX extra_index ON sqlar(mode)"
  unless (Native.readWithCatalogLimit? 1026 (← image)).isNone do
    throw (IO.userError "ignored trailing SQLAR index")
  discard <| sql ("DROP INDEX extra_index;" ++
    "WITH RECURSIVE n(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM n WHERE i<1023)" ++
    " INSERT INTO sqlar SELECT 'f'||i,33188,0,0,x'' FROM n;")
  unless (← sql "SELECT count(*) FROM sqlar") == "1025\n" &&
      (Native.readWithCatalogLimit? 1025 (← image)).isNone do
    throw (IO.userError "catalog budget changed member limit")
  IO.println "SQLAR native catalog budget checks passed"
