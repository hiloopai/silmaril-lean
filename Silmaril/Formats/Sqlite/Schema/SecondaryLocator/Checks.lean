module

import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Defs
import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.Sqlite.Integrity.WithoutRowid.PrimaryIndex.Defs
meta import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Defs

/-! Kernel controls on the plan, followed by evaluated checks against
independent index_xinfo output and records from the stock SQLite file. -/

namespace Silmaril.Formats.Sqlite.Schema.SecondaryLocator

open Silmaril.SQLite.Relational.Resolved
open Silmaril.SQLite.Relational.Resolved.SecondaryLocator

private abbrev lang : Language := ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

private abbrev a : Ordered (Fin 3) := ⟨0, "NOCASE", .asc⟩
private abbrev v : Ordered (Fin 3) := ⟨1, "BINARY", .asc⟩
private abbrev b : Ordered (Fin 3) := ⟨2, "BINARY", .desc⟩
private abbrev pk : ColumnKey 3 := ⟨b, [a]⟩

private def created (name : String) (key : ColumnKey 3)
    (kind : Uniqueness := .nonunique) : CreatedIndex lang 3 :=
  let lift := fun (k : Ordered (Fin 3)) => Ordered.mk (Term.column k.value) k.collation k.direction
  ⟨name, kind, ⟨lift key.first, key.rest.map lift⟩, none⟩

private abbrev w : Table lang where
  name := "w"
  mode := .strict
  width := 3
  column := Vector.get #v[⟨"a", .strict .text, some "NOCASE", false⟩,
    ⟨"v", .strict .int, none, false⟩, ⟨"b", .strict .int, none, false⟩]
  source _ := .supplied none
  layout := .withoutRowid pk
  created := [
    created "same" ⟨v, [⟨0, "nocase", .desc⟩]⟩,
    created "diff" ⟨v, [⟨0, "BINARY", .desc⟩]⟩,
    created "allkey" ⟨{ a with direction := .desc }, [{ b with direction := .asc }]⟩ .unique,
    created "plain" ⟨v, []⟩,
    created "repeats" ⟨v, [{ b with direction := .asc }, b]⟩]

example : w.WF where
  names := by unfold Function.Injective; decide +kernel
  types := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨trivial, trivial, trivial⟩
  supplied := ⟨0, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied none⟩
  layout := Layout.Valid.clustered (t := w) pk (fun _ _ => rfl)

private def summary (i : Fin w.created.length) :=
  (plan? w i).map fun p => (p.aux, List.ofFn fun j => (p.slot j).val)

example : summary 0 = some ([b], [2, 1]) := by decide +kernel
example : summary 1 = some ([b, a], [2, 3]) := by decide +kernel
example : summary 2 = some ([], [1, 0]) := by decide +kernel
example : summary 3 = some ([b, a], [1, 2]) := by decide +kernel
example : summary 4 = some ([a], [1, 3]) := by decide +kernel

-- Width must be exact. The second field of diff has the wrong collation.
example : ((plan? w 1).bind fun p => p.gather? [1, 2, 3]) = none := rfl
example : ((plan? w 0).bind fun p => p.gather? [1, 2, 3, 4]) = none := rfl
example : ((plan? w 1).bind fun p => p.gather? [1, 2, 3, 4]) = some [3, 4] := rfl

private abbrev single (idx : CreatedIndex lang 3) : Table lang := { w with created := [idx] }

example : plan? { w with layout := .rowid none } 0 = none := rfl
example : plan? (single { w.created[0] with predicate := some () }) 0 = none := rfl
example : plan? (single { w.created[0] with
    terms := ⟨⟨.column 1, "BINARY", .asc⟩, [⟨.expression (), "BINARY", .asc⟩]⟩ }) 0 = none := rfl
example : plan? { w with layout := .withoutRowid ⟨a, [⟨0, "nocase", .desc⟩]⟩ } 0 = none := rfl

-- Compare every metadata row, including ordinal and key flag, without
-- using any of these observations to construct a plan.
private def lines (name : String) (root keyWidth : Nat) (terms : List (Ordered (Fin 3))) :=
  terms.zipIdx.map fun (k, j) =>
    let desc := if k.direction == Direction.desc then 1 else 0
    let key := if j < keyWidth then 1 else 0
    s!"{name}|{root}|{j}|{k.value.val}|{(w.column k.value).name}|{desc}|{k.collation}|{key}"

private def metadata? : Option String := do
  let mut rows := lines w.name 2 2 (pk.columns ++ [v])
  for i in List.finRange w.created.length do
    let p ← plan? w i
    rows := rows ++ lines w.created[i].name (3 + i.val) p.key.columns.length p.fields
  return String.intercalate "\n" (["3.54.1"] ++ rows ++ ["ok", ""])

#guard metadata? == some (include_str "data/xinfo.txt")

private def file : Bytes := ⟨include_bytes "data/locator.db"⟩

private def records? (root : Nat) : Option (List (List Value)) := do
  let header ← Integrity.decodeHeader? file
  let stream ← Integrity.WithoutRowid.PrimaryIndex.scan? file header root
  return stream.records.map (·.valuesPhysical)

-- Fixture rows in declaration order. Expected traversal order is supplied
-- independently for each root. No sorting by the model under test.
private abbrev alice : Vector Value 3 := #v[.text "Alice", .integer 1, .integer 7]
private abbrev bob : Vector Value 3 := #v[.text "Bob", .integer 2, .integer 9]
private abbrev cal : Vector Value 3 := #v[.text "Cal", .null, .integer 2]
private abbrev dee : Vector Value 3 := #v[.text "Dee", .null, .integer 3]
private abbrev ace : Vector Value 3 := #v[.text "ace", .null, .integer 3]

#guard records? 2 == some ([bob, alice, ace, dee, cal].map fun r => [r[2], r[0], r[1]])

private def check (i : Fin w.created.length) (rows : List (Vector Value 3)) : Bool :=
  match plan? w i, records? (3 + i.val) with
  | some p, some actual =>
    actual == rows.map (fun r => p.fields.map fun k => r.get k.value) &&
    actual.mapM p.gather? == some (rows.map fun r => [r[2], r[0]])
  | _, _ => false

-- In the NULL group, NOCASE DESC puts "ace" last and BINARY DESC first.
-- The plain and repeated keys break their b = 3 tie by the appended a.
#guard check 0 [dee, cal, ace, alice, bob]
#guard check 1 [ace, dee, cal, alice, bob]
#guard check 2 [dee, cal, bob, alice, ace]
#guard check 3 [ace, dee, cal, alice, bob]
#guard check 4 [cal, ace, dee, alice, bob]

end Silmaril.Formats.Sqlite.Schema.SecondaryLocator
