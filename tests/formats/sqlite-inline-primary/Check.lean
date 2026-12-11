module

import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Thms
import SqliteCreate.Session.ImmutableSchema
import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
meta import Silmaril.Formats.Sqlite.BTree.Rowid.Defs
meta import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs
meta import SqliteCreate.Session.ImmutableSchema

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Resolved
open Silmaril.Formats.Sqlite.Schema.InlinePrimary
open SqliteSession.ImmutableSchema (parse)

private abbrev lang : Language := ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

private def catalog (dir : System.FilePath) (name : String) :
    IO (Nat × Integrity.SchemaRow × List (List Value)) := do
  let bad := IO.userError s!"catalog read: {name}"
  let some img := File.parse? ⟨← IO.FS.readBinFile (dir / name)⟩ | throw bad
  let mut cur ← IO.ofExcept ((BTree.Rowid.openCursor img 1).mapError reprStr)
  let mut records := []
  repeat
    let some (_, recd, next) ← IO.ofExcept (cur.next.mapError reprStr) | break
    let some values := recd.values? img.header.encoding | throw bad
    records := values.toList :: records
    cur := next
  let owner :: rest := records.reverse | throw bad
  let some row := Integrity.SchemaRow.ofRecord? owner | throw bad
  return (img.header.schemaFormat, row, rest)

-- Compare every field of the session's returned read layout.
private def observe (x : SqliteSession.ImmutableSchema.Layout) :=
  (x.table.name, x.table.root, x.table.strict,
   x.table.columns.map (fun c => (c.name, c.declared, c.primary, c.notNull)),
   x.info.map (fun c => (c.affinity, c.collation, c.defaultValue)))

-- Untrusted hints only. The existing session parser rejects WITHOUT ROWID.
-- Remove just that suffix for column discovery. Keep the original row for elaborate.
private def suggest (row : Integrity.SchemaRow) : IO Columns := do
  let suffix := ", WITHOUT ROWID"
  let text := if row.sql.endsWith suffix then (row.sql.dropEnd suffix.length).toString else row.sql
  let parsed ← IO.ofExcept (parse row.name row.rootPage text)
  parsed.table.columns.mapM fun c => do
    let some ty := Silmaril.SQLite.Relational.StrictType.ofDeclaredType c.declared
      | throw (IO.userError "unsupported candidate type")
    return ⟨c.name, .strict ty, none, c.notNull⟩

private def cause {α} (x : Except Stop α) : Option Stop :=
  match x with | .ok _ => none | .error why => some why

private def sameLayout (dir : System.FilePath) (left right : String) : IO Unit := do
  let (_, r, _) ← catalog dir left
  let (_, s, _) ← catalog dir right
  let x ← IO.ofExcept (parse r.name r.rootPage r.sql)
  let y ← IO.ofExcept (parse s.name s.rootPage s.sql)
  unless r.sql != s.sql && observe x == observe y do throw (IO.userError "lost collision control")

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk path
  sameLayout dir "INT-0-0" "INT-1-0"
  sameLayout dir "INTEGER-1-0" "plain"
  for ty in ["INT", "INTEGER"] do
    for desc in [0,1] do
      for wr in [0,1] do
        let name := s!"{ty}-{desc}-{wr}"
        let bad := IO.userError name
        let (fmt, row, rest) ← catalog dir name
        if wr == 1 then
          let .error _ := parse row.name row.rootPage row.sql | throw bad
        let cols ← suggest row
        let e ← IO.ofExcept ((elaborate fmt row cols).mapError reprStr)
        let t := e.table lang
        let some k := t.primaryKey? | throw bad
        unless t.name == "t" && t.width == 2 && k.rest.isEmpty && k.first.value.val == 1 &&
            k.first.collation == "binary" && (k.first.direction == .desc) == (desc == 1) do throw bad
        let isAlias := ty == "INTEGER" && desc == 0 && wr == 0
        match t.layout with
        | .withoutRowid _ => unless wr == 1 && rest.isEmpty do throw bad
        | .alias i .ordinary => unless isAlias && i.val == 1 && rest.isEmpty do throw bad
        | .rowid (some idx) =>
          unless !isAlias && wr == 0 && idx.slot == 0 &&
              rest == [[.text "index", .text (idx.name t.name), .text t.name, .integer 3, .null]] do
            throw bad
        | _ => throw bad
  let (fmt, row, _) ← catalog dir "wide"
  let cols ← suggest row
  let e ← IO.ofExcept ((elaborate fmt row cols).mapError reprStr)
  unless cols.length == 4 && e.primary.position.val == 0 && e.primary.direction == .desc &&
      e.primary.tree == .index do throw (IO.userError "other owner")
  let (fmt, row, _) ← catalog dir "INTEGER-1-0"
  let cols ← suggest row
  for name in ["plain", "table-key"] do
    let (_, other, _) ← catalog dir name
    unless cause (elaborate fmt other cols) == some .declaration do throw (IO.userError name)
  unless cause (elaborate 3 row cols) == some .format &&
      cause (elaborate fmt { row with tableName := "wrong" } cols) == some .owner &&
      cause (elaborate fmt row cols.reverse) == some .declaration &&
      cause (elaborate fmt row (cols ++ cols)) == some .columns &&
      cause (elaborate fmt { row with sql := row.sql ++ " /* extra */" } cols) == some .declaration do
    throw (IO.userError "unexpected elaboration")
  IO.println "inline PK catalog, both parser collisions, all layouts and refusal controls passed"
