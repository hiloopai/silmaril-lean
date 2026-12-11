module

public import Silmaril.Semantics.SQLite.Relational.Schema.Projection.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Schema.Projection.Validity

/-! Projection of a resolved declaration to a D2 table and its lookup laws. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.Projection

variable {L : Language} (t : Table L) (wf : t.WF) (ok : Supported t)
  (fks : List (ForeignKey (Fin t.width)))

theorem normalize_eq_iff (a b : String) :
    normalize a = normalize b ↔ nameKey a = nameKey b :=
  String.ofList_inj

/-- Metadata for one table. FK declarations must already refer to this
table's child positions and use D2 parent names. Keep `t` for order, origin
and allocation. D2 has no fields for those distinctions. -/
def toTableSchema (t : Table L) (wf : t.WF) (ok : Supported t)
    (fks : List (ForeignKey (Fin t.width))) : TableSchema Affinity (L.expr (Fin t.width)) where
  mode := t.mode
  width := t.width
  column := column t
  uniqueNames := fun _ _ eq => wf.names ((normalize_eq_iff _ _).mp eq)
  organization := t.layout.organization
  generation i := (t.source i).generation
  suppliedExists := wf.supplied
  inputsSupplied := by exact Proofs.SQLite.Schema.Projection.directInputs t ok.1
  primaryKey := t.primaryKey?.map ColumnKey.positions
  primaryKeySupplied := by exact Proofs.SQLite.Schema.Projection.primarySupplied t wf
  organizationKey := by
    have h := Proofs.SQLite.Schema.Projection.organizationKey t wf
    split <;> simp_all [column]
  uniqueKeys := t.uniqueKeys.map (·.key.positions)
  checks := t.checks
  foreignKeys := fks

/-- Test the additional D2 restrictions on an already well-formed table. -/
def project? (t : Table L) (wf : t.WF) (fks : List (ForeignKey (Fin t.width))) :
    Option (TableSchema Affinity (L.expr (Fin t.width))) :=
  if ok : Supported t then some (toTableSchema t wf ok fks) else none

theorem project?_eq_some_iff {schema : TableSchema Affinity (L.expr (Fin t.width))} :
    project? t wf fks = some schema ↔ ∃ ok, toTableSchema t wf ok fks = schema := by
  unfold project?
  split <;> simp_all

theorem project?_eq_none_iff : project? t wf fks = none ↔ ¬Supported t := by
  unfold project?
  split <;> simp_all

/-- Exact D2 lookup on a normalized name agrees with SQLite identifier
comparison at the original position, in both directions. -/
theorem findColumn_iff (name : String) (i : Fin t.width) :
    (toTableSchema t wf ok fks).findColumn (normalize name) = some i ↔
    nameKey (t.column i).name = nameKey name :=
  ((toTableSchema t wf ok fks).findColumn_eq_some_iff _ i).trans (normalize_eq_iff _ _)

/-- Resolve the original key's names in D2, retaining order and multiplicity. -/
theorem resolve_key (k : ColumnKey t.width) :
    (k.columns.mapM fun a =>
      (toTableSchema t wf ok fks).findColumn (normalize (t.column a.value).name)) =
    some k.positions.columns := by
  have lookup (i : Fin t.width) := (findColumn_iff t wf ok fks (t.column i).name i).2 rfl
  simp only [lookup]
  exact List.mapM_pure (m := Option) (l := k.columns) (f := Ordered.value)

theorem column_metadata (i : Fin t.width) :
    (toTableSchema t wf ok fks).column i =
      { t.column i with name := normalize (t.column i).name } := rfl

theorem row_metadata :
    (toTableSchema t wf ok fks).organization = t.layout.organization ∧
    (toTableSchema t wf ok fks).generation = (fun i => (t.source i).generation) ∧
    (toTableSchema t wf ok fks).checks = t.checks :=
  ⟨rfl, rfl, rfl⟩

theorem keys :
    (toTableSchema t wf ok fks).primaryKey = t.primaryKey?.map ColumnKey.positions ∧
    (toTableSchema t wf ok fks).uniqueKeys = t.uniqueKeys.map (·.key.positions) ∧
    (toTableSchema t wf ok fks).foreignKeys = fks :=
  ⟨rfl, rfl, rfl⟩

end Silmaril.SQLite.Relational.Resolved.Projection
