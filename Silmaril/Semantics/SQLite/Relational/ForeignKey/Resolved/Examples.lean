module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table Schema)

private abbrev lang : Language :=
  ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

private abbrev store : TableSchema Affinity Unit where
  mode := .strict
  width := 2
  column i := { name := if i = 0 then "a" else "b", type := .strict .text }
  uniqueNames := by decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial
  foreignKeys := [⟨⟨0, [1]⟩, "P", ⟨"A", ["b"]⟩⟩]

private abbrev child : Table lang where
  name := "c"
  mode := .strict
  width := 2
  column i := { name := if i = 0 then "B" else "A", type := .strict .text }
  source _ := .supplied none
  layout := .rowid none

private abbrev parent : Table lang :=
  { child with name := "p", layout := .withoutRowid ⟨⟨0, "binary", .asc⟩, [⟨1, "binary", .desc⟩]⟩ }

private abbrev storeParent : TableSchema Affinity Unit :=
  { store with
    column := fun i => { name := if i = 0 then "A" else "b", type := .strict .text }
    uniqueNames := by decide
    uniqueKeys := [⟨0, [1]⟩]
    foreignKeys := [] }

private def catalog : Catalog Affinity Unit where
  tables n := if n == "C" then some store else if n == "P" then some storeParent else none
  objects := {}

private def legacyPositions : Option (List Nat) := do
  let source ← catalog.tables "C"
  let fk ← source.foreignKeys[0]?
  let t ← catalog.tables fk.parentTable
  let pairs ← fk.resolveParent t
  return pairs.map fun pair => pair.2.val

#guard legacyPositions == some [0, 1]

private def positions (c : Table lang) : Option (List (Nat × Nat)) := do
  let s : Schema lang := { relations := { tables := [(c, .ordinary), (parent, .ordinary)] } }
  let b ← fromCatalog? s catalog "C" 0
  return b.pairs.map fun (i, term) => (i.val, term.value.val)

#guard positions child == some [(1, 1), (0, 0)]
#guard positions { child with name := "other" } == none
#guard positions { child with column := fun i => { (child.column i) with name := toString i.val } } == none

private abbrev override : Table lang :=
  { parent with layout := .withoutRowid ⟨⟨0, "nocase", .asc⟩, []⟩ }

example : parentTerms? override none = some [⟨0, "nocase", .asc⟩] := rfl

#guard (parentTerms? override (some ⟨"b", []⟩)).isNone
#guard (parentTerms? { override with uniqueKeys := [⟨1, ⟨⟨0, "binary", .desc⟩, []⟩⟩] }
  (some ⟨"b", []⟩)).isSome

-- Two copies of the first column cover only one of the requested positions.
#guard !(eligible parent ⟨⟨0, "binary", .asc⟩, [⟨0, "binary", .asc⟩]⟩ [0, 1])

end Silmaril.SQLite.Relational.ForeignKey.Binding
