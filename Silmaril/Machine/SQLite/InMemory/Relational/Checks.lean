module

import Silmaril.Machine.SQLite.InMemory.Relational.Thms

namespace Silmaril.Machine.SQLite.InMemory.Relational.Checks

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor (Target)

private def semantics : TableSemantics SqlValue Affinity Unit where
  evalGenerated _ _ := none
  evalCheck _ _ := none
  keyEqual _ _ a b := decide (a = b)
  foreignEqual _ _ a b := decide (a = b)

private def schema : TableSchema Affinity Unit where
  mode := .dynamic
  width := 1
  column _ := ⟨"value", .dynamicAny, none, false⟩
  uniqueNames := fun {_ _} _ => Subsingleton.elim _ _
  organization := .rowid none
  generation _ := none
  suppliedExists := ⟨0, rfl⟩
  inputsSupplied := by simp
  primaryKeySupplied := by simp
  organizationKey := trivial

private def valueColumn : schema.Index := ⟨0, by decide⟩

private def genericRow (id : Int64) (value : SqlValue) :
    TableRow ValueModel.sqlValue schema :=
  TableRow.ofCells id (fun _ => ⟨value, rfl⟩)

private def checked : CheckedTable ValueModel.sqlValue semantics schema :=
  ⟨[genericRow 1 .null, genericRow 2 .null], by decide⟩

private def raw : Table :=
  ⟨["value"], [⟨1, [.null]⟩, ⟨2, [.null]⟩]⟩

private theorem rowObserves (id : Int64) :
    RowObserves schema ⟨id, [.null]⟩ (genericRow id .null) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i
  have hi : i = valueColumn := by
    apply Fin.ext
    simp [valueColumn]
    have bound : i.val < 1 := by simpa [schema] using i.isLt
    omega
  subst i
  exact ⟨.null, rfl, rfl⟩

private theorem observes : TableObserves (sem := semantics) schema raw checked := by
  refine ⟨rfl, ?_⟩
  exact List.Forall₂.cons (rowObserves 1) (List.Forall₂.cons (rowObserves 2) List.Forall₂.nil)

example : raw.readCell 0 1 = .ok (some .null) := rfl

example : raw.readCell 0 3 = .ok none := rfl

/-- Duplicate tuples are retained: the two generic rows carry equal cell lists
at different rowids. -/
example : checked.values = [[.null], [.null]] := rfl

example :
    raw.readCell 0 1 = .ok ((⟨schema, valueColumn, checked⟩ : Target semantics).lookup 1) :=
  observes.readCell_eq_lookup valueColumn 1

example : (⟨schema, valueColumn, checked⟩ : Target semantics).Matches 1 (some .null) :=
  observes.readCell_matches valueColumn 1 rfl

end Silmaril.Machine.SQLite.InMemory.Relational.Checks
