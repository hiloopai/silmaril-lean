module

import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms
import SqliteCreate.Session.ImmutableSchema
meta import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Defs
meta import SqliteCreate.Session.ImmutableSchema

open Silmaril.Formats.Sqlite Silmaril.SQLite.Relational.Resolved
open Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration

private abbrev lang : Language := ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩
private abbrev cols : Schema.InlinePrimary.Columns :=
  [⟨"a", .strict .integer, none, false⟩, ⟨"v", .strict .text, none, false⟩, ⟨"b", .strict .int, none, false⟩]

private def single (tree : TreeKind) : Clause 3 :=
  .onTable tree ⟨⟨"A", "binary", .desc⟩, []⟩

private def pair (tree : TreeKind) : Clause 3 :=
  .onTable tree ⟨⟨"B", "binary", .desc⟩, [⟨"A", "binary", .asc⟩]⟩

private def cause {α} (x : Except Stop α) : Option Stop :=
  match x with | .ok _ => none | .error why => some why

example : cause (resolve 3 "t" cols (pair .table)) = some .format := by decide +kernel
example : cause (resolve 4 "t"
    [⟨"a", .strict .integer, none, false⟩, ⟨"A", .strict .int, none, false⟩]
    (.onTable .table ⟨⟨"a", "binary", .asc⟩, []⟩)) = some .columns := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .table
    ⟨⟨"z", "binary", .asc⟩, []⟩)) = some .unknownColumn := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .index
    ⟨⟨"b", "binary", .desc⟩, [⟨"B", "binary", .asc⟩, ⟨"a", "binary", .asc⟩]⟩)) =
    some .repeatedColumn := by decide +kernel
example : cause (resolve 4 "t" cols (.onTable .table
    ⟨⟨"v", "nocase", .asc⟩, []⟩)) = some .collation := by decide +kernel

-- Table constraints are independent structural inputs. No SQL parsing
-- or catalog evidence is inferred from comparing them with stock controls.
public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  for wr in [0,1] do
    let tree : TreeKind := if wr == 0 then .table else .index
    for (form, c) in [("inline", .onColumn ⟨0, .desc, tree⟩),
        ("single", single tree), ("pair", pair tree)] do
      let name := s!"{form}-{wr}"
      let bad := IO.userError name
      let sql ← IO.FS.readFile (System.FilePath.mk path / (name ++ ".sql"))
      let row : Integrity.SchemaRow := ⟨"table", "t", "t", 2, sql⟩
      let r ← IO.ofExcept ((resolve 4 "t" cols c).mapError reprStr)
      let declared := r.key.columns.map fun t => (t.value.val, t.direction)
      let expected := if form == "pair" then [(2, Direction.desc), (0, Direction.asc)] else [(0, .desc)]
      unless declared == expected do throw bad
      let t := r.table lang
      let some pk := t.primaryKey? | throw bad
      let isAlias := form == "single" && wr == 0
      unless pk.columns.map (fun k => (k.value.val, k.direction)) ==
          (if isAlias then [(0, .asc)] else expected) do throw bad
      match t.layout with
      | .alias _ .ordinary => unless isAlias && t.entries.length == 1 do throw bad
      | .withoutRowid _ => unless wr == 1 && t.entries.length == 1 do throw bad
      | .rowid (some idx) =>
        unless wr == 0 && !isAlias && idx.name t.name == "sqlite_autoindex_t_1" &&
            t.entries.length == 2 do throw bad
      | _ => throw bad
      if form == "inline" then
        let .ok e := Schema.InlinePrimary.elaborate 4 row cols | throw bad
        unless (ofInline e).key.columns == r.key.columns do throw bad
      else
        let .error .declaration := Schema.InlinePrimary.elaborate 4 row cols | throw bad
        let .error _ := SqliteSession.ImmutableSchema.parse row.name row.rootPage row.sql | throw bad
  IO.println "inline bridge, table-level DESC, ordered composite keys and stops passed"
