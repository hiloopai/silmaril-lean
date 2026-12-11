module

import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Defs
meta import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite
open Schema.ClusteredSecondary
open Integrity.WholeImage (read)

private def limits : BTree.Wire.Tree.Limits := ⟨8, 2, 1024, 1⟩
private def file (dir : System.FilePath) (name : String) : IO Bytes := do
  return ⟨← IO.FS.readBinFile (dir / name)⟩

private def decode? (e : BTree.Wire.Tree.Entry) : Option (List Value) := do
  let .indexRecord raw := e | none
  return (← Record.decode? .utf8 (Bytes.ofList raw)).toList

private def first : Schema.Clustered.Row := ⟨1, none, -3⟩
private def second : Schema.Clustered.Row := ⟨5, some 22, -3⟩
private def third : Schema.Clustered.Row := ⟨5, some 22, 4⟩
private def last : Schema.Clustered.Row := ⟨-2, some 11, 7⟩

private def check (dir : System.FilePath) (name : String) : IO Unit := do
  let s ← IO.ofExcept ((read (← file dir name) limits).mapError reprStr)
  let b ← IO.ofExcept ((Schema.ClusteredSecondary.bind s).mapError reprStr)
  let .error .catalog := Schema.Clustered.bind s | throw (IO.userError "changed singleton gate")
  let root := if name == "moved" then 3 else 2
  unless b.owner.primary.tree.assembly.root == root && b.secondary.tree.assembly.root == root + 1 &&
      b.owner.rows? == some [first, second, third, last] do throw (IO.userError "owner or roots")
  if name == "renamed" then
    unless b.spec.name == "ix" && b.owner.names.a == "other" do throw (IO.userError "identifiers")
  let some actual := b.secondary.tree.assembly.entries.mapM decode? | throw (IO.userError "decode")
  let full := name == "ab"
  let pos := b.plan.fields.map fun k => k.value.val
  let slots := List.ofFn fun j => (b.plan.slot j).val
  unless b.plan.key.columns.length == 2 && pos == (if full then [0,2] else [1,0,2]) &&
      slots == (if full then [1,0] else [2,1]) &&
      b.plan.fields.all (fun k => k.collation == "binary" && k.direction == .asc) do
    throw (IO.userError "descriptor")
  -- Independent traversal orders, including a tie on (v,a).
  let rows := if full then [last, first, second, third] else [first, last, second, third]
  let expected := rows.map b.project
  let keys := rows.map fun r => [Value.integer r.b, .integer r.a]
  let gathered := actual.mapM b.plan.gather?
  match name with
  | "orphan" =>
    let absent := [Value.integer 6, .integer 5]
    unless actual != expected && gathered == some (keys.take 3 ++ [absent]) &&
        !keys.contains absent do throw (IO.userError "lost orphan")
  | "stale" =>
    unless actual != expected && gathered == some keys do throw (IO.userError "lost stale value")
  | "short" =>
    unless actual.length == 4 && gathered.isNone do throw (IO.userError "truncated record")
  | _ =>
    unless actual == expected && gathered == some keys do throw (IO.userError s!"projection: {name}")

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  let dir := System.FilePath.mk path
  for name in ["ab", "va", "moved", "renamed", "orphan", "stale", "short"] do check dir name
  for (name, why) in [("singleton", Schema.Clustered.Refusal.catalog), ("extra", .catalog),
      ("owner-key", .declaration), ("owner", .declaration), ("desc", .declaration),
      ("collation", .declaration), ("partial", .declaration), ("reordered", .declaration),
      ("table-family", .family), ("index-family", .family)] do
    let s ← IO.ofExcept ((read (← file dir name) limits).mapError reprStr)
    if name == "singleton" then
      let b ← IO.ofExcept ((Schema.Clustered.bind s).mapError reprStr)
      unless (Owner.ofSingleton b).rows? == b.rows? do throw (IO.userError "singleton projection")
    let .error reason := Schema.ClusteredSecondary.bind s | throw (IO.userError s!"bound {name}")
    unless reason == why do throw (IO.userError s!"wrong refusal for {name}")
  let .error (.tree 4 _) := read (← file dir "root") limits | throw (IO.userError "missing root")
  let .error (.ownership _) := read (← file dir "shared") limits | throw (IO.userError "shared root")
  IO.println "clustered secondary binding, physical projections, refusals and content controls passed"
