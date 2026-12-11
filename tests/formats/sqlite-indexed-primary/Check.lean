module

import Silmaril.Formats.Sqlite.Schema.IndexedPrimary.Thms
meta import Silmaril.Formats.Sqlite.Schema.IndexedPrimary.Defs

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.SQLite.Relational.Resolved
open Schema.IndexedPrimary
open Integrity (Scalar Key)
open Integrity.WholeImage (Snapshot read)

private def cols (textKey : Bool) : Schema.InlinePrimary.Columns :=
  [⟨"a", .strict (if textKey then .text else .integer), none, false⟩, ⟨"b", .strict .int, none, false⟩]

private def full (b a id : Int) : Key := [↑b, ↑a, ↑id]

-- A different locator never makes a repeated declared prefix unique.
example (k : Key) (i j : Int) (actual : List Key) :
    ¬ Valid [.desc, .asc] [k ++ [(i : Scalar)], k ++ [(j : Scalar)]] actual := by
  intro h
  simpa using h.unique

example (k : Key) (i : Int) (actual : List Key) :
    ¬ Valid [.desc, .asc] [⊥ :: k ++ [(i : Scalar)]] actual := by
  intro h
  exact h.nonnull _ List.mem_cons_self (by simp)

private def verify {file limits row cs c} {s : Snapshot file limits}
    {r : Schema.PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cs c}
    (name : String) (b : Schema.PrimaryRoles.Binding s row r) : IO Unit := do
  let bad := IO.userError name
  if ["alias", "cluster"].contains name then
    let .error .noCompanion := check b | throw bad
    return
  if name == "bad-suffix" then
    let .error .indexRecord := check b | throw bad
    return
  if name == "text-key" then
    let .error .keyType := check b | throw bad
    return
  let x ← IO.ofExcept ((inspect b).mapError fun err => s!"{name}: {reprStr err}")
  let matched := decide (x.actual.Perm x.expected)
  let nonnull := decide (∀ k ∈ x.expected, ⊥ ∉ k)
  let unique := decide (x.expected.map List.dropLast).Nodup
  let ordered := Integrity.adjacentOk (fun a b => decide (a < b))
    (x.actual.map (orderKey (directions r.key)))
  unless matched == (!["empty-index", "stale"].contains name) &&
      nonnull == (name != "null-key") && unique == (name != "duplicate-key") &&
      ordered == (name != "swapped") do throw bad
  let .ok pass := check b | throw bad
  unless pass == (matched && nonnull && unique && ordered) do throw bad
  match name with
  | "empty-index" => unless x.rows.length == 1 && x.actual.isEmpty do throw bad
  | "stale" => unless x.expected == [full 9 73 1] && x.actual == [full 9 74 1] do throw bad
  | "duplicate-key" => unless x.actual == [full 9 73 (-3), full 9 73 4] do throw bad
  | "signed" =>
    unless x.actual == [full 5 4 (-3), full 5 7 (-9223372036854775808),
        full (-9223372036854775808) 4 9223372036854775807] do throw bad
  | "interior" =>
    let .node p _ := x.index.2.assembly.tree | throw bad
    unless p.header.cellCount > 0 && x.actual.length == 120 && x.rows.length == 120 do throw bad
  | _ => pure ()

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected scratch directory")
  for name in ["alias", "cluster", "inline", "pair", "pair-mixed", "signed", "both", "zero",
      "interior", "text-key", "empty-index", "stale", "bad-suffix", "duplicate-key", "null-key", "swapped"] do
    let file : Bytes := ⟨← IO.FS.readBinFile (System.FilePath.mk path / name)⟩
    let s ← IO.ofExcept ((read file).mapError fun err => s!"{name}: {reprStr err}")
    let some o := s.forest.objects.find? (fun t => Schema.PrimaryRoles.named "t" t.1)
      | throw (IO.userError name)
    let some row := Integrity.SchemaRow.ofRecord? o.1.record | throw (IO.userError name)
    let fmt := s.free.image.header.schemaFormat
    let fields := cols (name == "text-key")
    if name == "inline" then
      let e ← IO.ofExcept ((Schema.InlinePrimary.elaborate fmt row fields).mapError reprStr)
      let b ← IO.ofExcept ((Schema.PrimaryRoles.bind s row (Schema.PrimaryDeclaration.ofInline e)
        (.inlineKey e)).mapError reprStr)
      verify name b
    else
      let terms : Silmaril.SQLite.Relational.Key (Ordered String) :=
        if name == "alias" then ⟨⟨"A", "binary", .desc⟩, []⟩
        else ⟨⟨"B", "binary", .desc⟩, [⟨"a", "binary", .asc⟩]⟩
      let tree : TreeKind := if name == "cluster" then .index else .table
      let e ← IO.ofExcept ((Schema.PrimaryDeclaration.checkTable fmt row fields tree terms).mapError reprStr)
      let b ← IO.ofExcept ((Schema.PrimaryRoles.bind s row e.resolution (.tableKey e)).mapError reprStr)
      verify name b
  IO.println "indexed primary projections, signed order, coverage and strict prefix controls passed"
