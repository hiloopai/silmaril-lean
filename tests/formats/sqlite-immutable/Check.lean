module

import SqliteSession.ImmutableSnapshot
import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
import Silmaril.Numeric.Ieee754.Decimal
import Physical
meta import SqliteSession.ImmutableSnapshot
meta import Silmaril.Formats.Csv.Typed.Codecs.Hex.Defs
meta import Silmaril.Numeric.Ieee754.Decimal
meta import Physical

/-! The runner builds Physical from the pinned rowid cursor source in scratch.
Compare the exact header and typed values in SQLite CLI quote mode for these
fixtures. No SQL is evaluated by the oracle inside the Lean reader. -/

open SqliteSession
open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.BTree.Rowid

private def quote (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

private def cell : Value → String
  | .null => "NULL"
  | .text s => quote s
  | .integer i => toString i.toInt
  | .real bits => Silmaril.Numeric.Ieee754.Decimal.repr bits
  | .blob bytes =>
    let hex := Silmaril.Formats.Csv.Typed.Codecs.Hex.encode bytes.toList
    "x" ++ quote (String.ofList (hex.map fun x => Char.ofNat x.toNat)).toLower

private def scan (image : File.Image) (limits : Limits := {}) : ImmutableSnapshot.Scan :=
  .ofCursor image (fun img root => openCursor img root limits) Cursor.next

private def checkRejected (s : ImmutableSnapshot) (sql reason : String) : IO Unit := do
  let [f] := (← IO.ofExcept (frames sql)).toList | throw (IO.userError "expected one frame")
  let .error msg := s.query (← IO.ofExcept f.parse) | throw (IO.userError s!"accepted {sql}")
  unless msg.contains reason do throw (IO.userError s!"{sql}: unexpected refusal {msg}")

private def invalidSlots : Except String Unit := do
  let layout ← ImmutableSchema.parse "t" 2 "CREATE TABLE t(x TEXT,k INTEGER PRIMARY KEY)"
  for bad in [[Value.null], [.null, .integer 7], [.null, .null, .null]] do
    if (layout.decode 7 bad).isOk then throw "accepted invalid alias or row width"
  unless (← layout.decode 7 [.null, .null]) == [.null, .integer 7] do throw "alias mismatch"

-- No user root may be touched while opening or reading the catalog.
private def checkCatalog (source : ImmutableSnapshot.Scan) : Except String Unit := do
  let schema ← source.read source.image 1
  let fromRows := fun rows => ImmutableSnapshot.open { source with
    read := fun _ root => if root == 1 then .ok rows else .error "unexpected user root" }
  let catalog ← fromRows schema
  let .rows _ result ← catalog.query (.select "sqlite_schema" none none none)
    | throw "expected catalog rows"
  unless result.length == schema.length do throw "lost catalog rows"
  let (key, record) :: _ := schema | throw "expected nonempty catalog"
  for bad in [[(key, record), (key, record)], [(0, record), (1, record)], schema.reverse] do
    if (fromRows bad).isOk then throw "accepted duplicate or unordered catalog"

public def main (args : List String) : IO Unit := do
  let [db, script] := args | throw (IO.userError "expected database and SELECT script")
  let some image := File.parse? ⟨← IO.FS.readBinFile db⟩ | throw (IO.userError "invalid image")
  let s ← IO.ofExcept (ImmutableSnapshot.open (scan image))
  IO.ofExcept invalidSlots
  IO.ofExcept (checkCatalog (scan image))
  for sql in ["CREATE TABLE t(x TEXT)", "DROP TABLE Items", "INSERT INTO Items VALUES(1)",
      "UPDATE Items SET n='oops' WHERE rowid=1", "DELETE FROM Items WHERE rowid=1"] do
    checkRejected s sql "requires SELECT"
  for name in ["shadow", "generated_cols", "no_rowid", "expr_default"] do
    checkRejected s s!"SELECT * FROM {name}" s!"unsupported table {name}"
  checkRejected s "SELECT * FROM display_items" "unsupported view"
  checkRejected s "SELECT * FROM ix_n" "unsupported index"
  checkRejected s "SELECT * FROM absent" "no such table"
  checkRejected s "SELECT * FROM plain WHERE k=22" "expected rowid"
  checkRejected s "SELECT * FROM backwards ORDER BY k" "expected rowid"
  -- The schema fits this limit. A later overflowing user record must
  -- propagate the cursor error, even after a matching first row.
  let small ← IO.ofExcept (ImmutableSnapshot.open (scan image { maxPayloadBytes := 1024 }))
  checkRejected small "SELECT * FROM big WHERE rowid=1" "payloadLimit"
  for frame in ← IO.ofExcept (frames (← IO.FS.readFile script)) do
    let .rows names rows ← IO.ofExcept (s.query (← IO.ofExcept frame.parse))
      | throw (IO.userError "expected SELECT")
    IO.println (String.intercalate "," (names.map quote))
    for row in rows do IO.println (String.intercalate "," (row.map cell))
