module

import Batteries.Data.Except
import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Thms
meta import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Resolved
open Schema.PrimaryRoles
open Integrity.WholeImage (Snapshot read)
open Schema.PrimaryDeclaration (checkTable ofInline)

private def limits : BTree.Wire.Tree.Limits := ⟨8, 2, 1024, 1⟩
private abbrev cols : Schema.InlinePrimary.Columns :=
  [⟨"a", .strict .integer, none, false⟩, ⟨"b", .strict .int, none, false⟩]

private abbrev Summary := Nat × Integrity.LeafKind × Option Nat × List Nat

private def observe {f row c} {s : Snapshot f limits}
    {r : Schema.PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}
    (b : Binding s row r) : Summary :=
  (b.owner.2.assembly.root, b.owner.2.assembly.family,
    b.companion.map (·.2.assembly.root), b.remaining.map (·.2.assembly.root))

private def attempt {f} (s : Snapshot f limits) (row : Integrity.SchemaRow)
    (form : String) : IO (Except Stop Summary) := do
  let fmt := s.free.image.header.schemaFormat
  if form == "inline" then
    let e ← IO.ofExcept ((Schema.InlinePrimary.elaborate fmt row cols).mapError reprStr)
    return (bind s row (ofInline e) (.inlineKey e)).map observe
  let tree : TreeKind := if form == "cluster" then .index else .table
  let terms : Silmaril.SQLite.Relational.Key (Ordered String) :=
    if form == "alias" then ⟨⟨"A", "binary", .desc⟩, []⟩
    else ⟨⟨"B", "binary", .desc⟩, [⟨"a", "binary", .asc⟩]⟩
  let e ← IO.ofExcept ((checkTable fmt row cols tree terms).mapError reprStr)
  return (bind s row e.resolution (.tableKey e)).map observe

private def check (dir : System.FilePath) (name form : String) (expected : Except Stop Summary) :
    IO Unit := do
  let bad := IO.userError name
  let file : Bytes := ⟨← IO.FS.readBinFile (dir / name)⟩
  let s ← IO.ofExcept ((read file limits).mapError fun err => s!"{name} {reprStr err}")
  let some o := s.forest.objects.find? (fun x => named "t" x.1) | throw bad
  let some row := Integrity.SchemaRow.ofRecord? o.1.record | throw bad
  let actual ← attempt s row form
  unless actual == expected do throw (IO.userError s!"{name} {reprStr actual}")
  if name == "alias" then
    -- Each changed row still yields a successful source check. Neither is the catalog row.
    for other in [{ row with rootPage := 4 }, { row with sql := row.sql ++ " " }] do
      let .error .identity ← attempt s other form | throw bad
  if name == "empty-index" then
    unless o.2.assembly.entries.length == 1 &&
        s.forest.objects.any (fun x => x.2.assembly.root == 3 && x.2.assembly.entries.isEmpty) do
      throw bad

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk path
  for form in ["alias", "inline", "pair", "cluster"] do
    let pk := form == "inline" || form == "pair"
    let kind : Integrity.LeafKind := if form == "cluster" then .index else .table
    check dir form form (.ok (2, kind, if pk then some 3 else none, []))
    check dir (form ++ "-mixed") form (.ok (4, kind, if pk then some 5 else none, [2,3,if pk then 6 else 5]))
  check dir "empty-index" "pair" (.ok (2, .table, some 3, []))
  for name in ["renamed", "owner", "text", "role"] do
    check dir name "pair" (.error .companionRecord)
  for name in ["missing", "duplicate"] do
    check dir name "pair" (.error .companionCount)
  check dir "unexpected" "alias" (.error .companionCount)
  check dir "collision" "alias" (.error .ownerCount)
  check dir "owner-family" "alias" (.error .family)
  check dir "cluster-family" "cluster" (.error .family)
  check dir "index-family" "pair" (.error .family)
  let .error (.ownership (.invalid issues)) := read ⟨← IO.FS.readBinFile (dir / "shared")⟩ limits
    | throw (IO.userError "shared root")
  unless issues.contains (.secondReference 2) do throw (IO.userError "missing second reference")
  let .error .catalog := read ⟨← IO.FS.readBinFile (dir / "reserved")⟩ limits
    | throw (IO.userError "reserved root")
  IO.println "same-image primary roles, catalog remainders and physical/binding stops passed"
