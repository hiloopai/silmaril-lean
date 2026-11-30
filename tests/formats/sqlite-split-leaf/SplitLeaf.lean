module
import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Thms
meta import Silmaril.Machine.SqliteVfs.Defs
meta import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.Defs
meta import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
meta import Silmaril.Formats.Sqlite.File.Defs

/-! Read page 2 of a database written by the pinned SQLite through two ordered
calls of the modeled read-only backing, for every split point. Each SQL line on
stdin is answered from the merged buffer in SQLite's list output format. The
same split on the file without its last byte, a real zero, is also checked. -/

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments (readFragments)
open Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend (query)

def fail {α : Type} (message : String) : IO α := throw (IO.userError message)

def file (bytes : Bytes) : FileState := { bytes, openMode := some .readOnly }

def split (bytes : Bytes) (offset size first : Nat) :=
  readFragments (readOnly bytes.length) ⟨0⟩ (file bytes) offset first [size - first]

/-- The frontend answer in SQLite's list output format, or its error. -/
def render (view : File.View) (sql : String) : String :=
  match query view 0 sql with
  | .ok result => String.join (result.rows.map fun row => "|".intercalate (row.map toString) ++ "\n")
  | .error .unsupportedSql => "error: unsupported SQL\n"
  | .error .unreadableLeaf => "error: unreadable leaf\n"
  | .error (.execution message) => s!"error: {message}\n"

def ofList (bytes : Bytes) : File.View := File.View.ofBytes (Silmaril.Formats.Bytes.ofList bytes)

public def main (args : List String) : IO UInt32 := do
  let [path] := args | fail "usage: SplitLeaf DATABASE < SQL"
  let source : Silmaril.Formats.Bytes := ⟨← IO.FS.readBinFile path⟩
  let some image := File.parse? source | fail "the database does not parse"
  let some page := image.page? 2 | fail "page 2 is missing"
  let size := image.header.pageSize
  unless size == 512 do fail s!"page size {size}"
  let offset := size
  let bytes := source.toList
  let expected := page.materialize.toList
  let truncated := bytes.dropLast
  unless bytes.getLast? == some 0 do fail "the last page byte is not a real zero"
  unless (File.parse? (Silmaril.Formats.Bytes.ofList truncated)).isNone do
    fail "the truncated file parses"
  let stdin ← IO.getStdin
  let mut statements := #[]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let sql := line.trimAscii.toString
    unless sql.isEmpty do statements := statements.push sql
  for first in (List.range (size - 1)).map (· + 1) do
    let complete := split bytes offset size first
    let some (.ok merged) := complete.reply | fail s!"split {first}: no full reply"
    unless merged == expected do fail s!"split {first}: merged bytes differ from the page"
    match complete.trace with
    | [⟨.read _ _ _, (.ok _ : ReadReply)⟩, ⟨.read _ _ _, (.ok _ : ReadReply)⟩] => pure ()
    | _ => fail s!"split {first}: a call was not a full read"
    let some (.shortRead padded) := (split truncated offset size first).reply
      | fail s!"split {first}: the missing byte did not give a short read"
    unless padded == expected do fail s!"split {first}: the padded buffer differs from the page"
    for sql in statements do
      let answer := render page sql
      unless render (ofList merged) sql == answer do
        fail s!"split {first}: {sql} differs from the parsed page"
      unless render (ofList padded) sql == answer do
        fail s!"split {first}: {sql} on the padded buffer differs from the parsed page"
  for sql in statements do
    IO.println s!"-- {sql}"
    IO.print (render page sql)
  return 0
