module

import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Thms
meta import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Defs

namespace Silmaril.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational.Resolved (Language Table ColumnKey CreatedIndex)

-- A three-cycle distinguishes the permutation from its inverse.
example : keySlots ([0, 1, 2] : List (Fin 3)) [1, 2, 0] = [2, 0, 1] := rfl

private abbrev lang : Language :=
  ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

private abbrev src : TableSchema Affinity Unit where
  mode := .strict
  width := 2
  column i := { name := if i = 0 then "x" else "y", type := .strict .integer }
  uniqueNames := by decide
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

private abbrev child : Table lang where
  name := "c"
  mode := .strict
  width := 2
  column := src.column
  source _ := .supplied none
  layout := .rowid none

private abbrev ab : ColumnKey 2 := ⟨⟨0, "binary", .asc⟩, [⟨1, "binary", .asc⟩]⟩

private abbrev parent : Table lang where
  name := "p"
  mode := .strict
  width := 2
  column i := { name := if i = 0 then "a" else "b", type := .strict .integer }
  source _ := .supplied none
  layout := .rowid none
  uniqueKeys := [⟨0, ab⟩]

private def mapping (p : Table lang) (target : Option (Key String))
    (fromCols : Key src.Index := ⟨0, [1]⟩) : Option (List (Nat × Nat) × List Nat) := do
  let b ← bindWithKey? src child p fromCols target
  return (b.pairs.map (fun pair => (pair.1.val, pair.2.value.val)), b.order)

private abbrev forward : Option (Key String) := some ⟨"a", ["b"]⟩
private abbrev reverse : Option (Key String) := some ⟨"b", ["a"]⟩

example : mapping parent forward = some ([(0, 0), (1, 1)], [0, 1]) := by decide +kernel
example : mapping parent reverse = some ([(0, 1), (1, 0)], [1, 0]) := by decide +kernel
#guard mapping parent reverse ⟨0, [0]⟩ == some ([(0, 1), (0, 0)], [1, 0])
#guard (mapping parent none).isNone
#guard (mapping parent (some ⟨"a", ["A"]⟩)).isNone
#guard (mapping parent (some ⟨"a", []⟩) ⟨0, []⟩).isNone

private abbrev override : ColumnKey 2 := ⟨⟨1, "nocase", .desc⟩, [⟨0, "binary", .asc⟩]⟩
private abbrev pk : Table lang :=
  { parent with layout := .withoutRowid override, uniqueKeys := [] }

#guard mapping pk none == some ([(0, 1), (1, 0)], [0, 1])
#guard (mapping pk reverse).isNone
#guard mapping { pk with uniqueKeys := parent.uniqueKeys } reverse == mapping parent reverse

private abbrev created : CreatedIndex lang 2 where
  name := "k"
  uniqueness := .unique
  terms := ⟨⟨.column 0, "binary", .asc⟩, [⟨.column 1, "binary", .desc⟩]⟩

private abbrev onlyIndex (k : CreatedIndex lang 2) : Table lang :=
  { parent with uniqueKeys := [], created := [k] }

#guard mapping (onlyIndex created) reverse == mapping parent reverse
#guard (mapping (onlyIndex { created with uniqueness := .nonunique }) reverse).isNone
#guard (mapping (onlyIndex { created with predicate := some () }) reverse).isNone
#guard (mapping (onlyIndex { created with
  terms := ⟨created.terms.first, [⟨.expression (), "binary", .asc⟩]⟩ }) reverse).isNone

private abbrev repeated : CreatedIndex lang 2 :=
  { created with terms := ⟨created.terms.first, [created.terms.first]⟩ }

-- SQLite can select k(a,a) even in the presence of UNIQUE(a,b).
-- The logical witness in the second case covers (a,b) exactly once.
#guard (mapping (onlyIndex repeated) forward).isNone
#guard mapping { parent with created := [repeated] } forward == mapping parent forward

#guard (mapping { parent with layout := .rowid (some ⟨1, ⟨ab.first, [ab.first]⟩⟩) } none).isNone

end Silmaril.SQLite.Relational.ForeignKey.Binding
