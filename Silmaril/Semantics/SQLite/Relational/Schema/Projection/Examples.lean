module

import Silmaril.Semantics.SQLite.Relational.Schema.Projection.Thms

/-! Test metadata without postulating any SQL interpreter. Expressions here
record only a list of reads. -/

namespace Silmaril.SQLite.Relational.Resolved.Projection

private abbrev lang : Language where
  expr := List
  inputs := id
  query := Empty
  arity := Empty.elim
  step := fun _ => Empty

private abbrev codeKey (coll : String) : ColumnKey 3 :=
  ⟨⟨1, coll, .desc⟩, []⟩

private abbrev item : Table lang where
  name := "Item"
  mode := .strict
  width := 3
  column := Vector.get #v[⟨"ID", .strict .integer, none, false⟩,
    ⟨"Code", .strict .text, some "NOCASE", true⟩, ⟨"Derived", .strict .any, none, false⟩]
  source := Vector.get #v[.supplied none, .supplied none, .generated .stored [1, 0, 1]]
  layout := .alias 0 .ordinary
  uniqueKeys := [⟨0, codeKey "nocase"⟩]
  checks := [[2]]

private theorem wf : item.WF where
  names := by unfold Function.Injective; decide +kernel
  types := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨trivial, trivial, trivial⟩
  supplied := ⟨0, rfl⟩
  ranked := by
    refine ⟨Fin.val, ?_⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨.supplied _, .supplied _, .generated _ _ (by decide +kernel)⟩
  layout := Layout.Valid.alias _ _ rfl rfl

private theorem supported : Supported item := by decide +kernel

private abbrev fk : ForeignKey (Fin 3) := ⟨⟨1, []⟩, "parent", ⟨"value", []⟩⟩
private abbrev target := toTableSchema item wf supported [fk]

example : project? item wf [fk] = some target :=
  (project?_eq_some_iff ..).2 ⟨supported, rfl⟩

example : target.findColumn (normalize "cODE") = some (1 : Fin 3) :=
  (findColumn_iff ..).2 (by decide +kernel)

example : (target.column (1 : Fin 3)).collation = some "NOCASE" := rfl
example : (target.column (1 : Fin 3)).notNull = true := rfl
example : target.kind (2 : Fin 3) = .strict .any := rfl
example : target.organization = .rowid (some (0 : Fin 3)) := rfl
example : target.uniqueKeys = [⟨(1 : Fin 3), []⟩] := rfl
example : target.foreignKeys = [fk] := rfl
example : target.checks = [[2]] := rfl
example : (target.generation (2 : Fin 3)).map (·.inputs) =
    some ([1, 0, 1] : List (Fin 3)) := rfl

private abbrev clustered : Table lang :=
  { item with
    layout := .withoutRowid ⟨(codeKey "nocase").first, [⟨0, "binary", .asc⟩]⟩
    uniqueKeys := [] }

private theorem clusteredWF : clustered.WF where
  names := wf.names
  types := wf.types
  supplied := wf.supplied
  ranked := wf.ranked
  layout := .clustered _ (by unfold Table.supplied; decide +kernel)

private abbrev projected := toTableSchema clustered clusteredWF (by decide +kernel) []

example : projected.organization = .withoutRowid := rfl
example : projected.primaryKey.map Key.columns = some ([1, 0] : List (Fin 3)) := rfl

-- An ordinary rowid table can have a nullable, separately indexed PK.
private abbrev dynamic : Table lang where
  name := "ordinary"
  mode := .dynamic
  width := 1
  column := fun _ => ⟨"value", .dynamicAny, none, false⟩
  source := fun _ => .supplied none
  layout := .rowid (some ⟨0, ⟨⟨0, "binary", .asc⟩, []⟩⟩)

private theorem dynamicWF : dynamic.WF where
  names := by unfold Function.Injective; decide +kernel
  types := fun _ => trivial
  supplied := ⟨0, rfl⟩
  ranked := ⟨Fin.val, fun _ => .supplied none⟩
  layout := .indexed _ (fun _ _ => rfl) (fun _ h => Bool.noConfusion h)

private abbrev ordinary := toTableSchema dynamic dynamicWF (by decide +kernel) []

example : ordinary.organization = .rowid none := rfl
example : ordinary.primaryKey.map Key.columns = some ([0] : List (Fin 1)) := rfl
example : ordinary.requiresPrimaryKeyNotNull = false := rfl

-- Valid acyclic chain, outside the one-layer projection.
private abbrev chain : Table lang :=
  { item with source := Vector.get #v[.supplied none, .generated .virtual [0], .generated .stored [1]] }

private theorem chainWF : chain.WF where
  names := wf.names
  types := wf.types
  supplied := ⟨0, rfl⟩
  ranked := by
    refine ⟨Fin.val, ?_⟩
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    exact ⟨.supplied _, .generated _ _ (by decide +kernel), .generated _ _ (by decide +kernel)⟩
  layout := Layout.Valid.alias _ _ rfl rfl

example : project? chain chainWF [] = none :=
  (project?_eq_none_iff ..).2 (by decide +kernel)

example : ¬Supported { item with uniqueKeys := [⟨0, codeKey "binary"⟩] } := by decide +kernel
example : ¬Supported { item with layout := .withoutRowid (codeKey "binary") } := by decide +kernel
example : ¬Supported { item with source := fun _ => .supplied (some []) } := by decide +kernel
example : ¬Supported { item with created :=
    [⟨"extra", .unique, ⟨⟨.column 0, "binary", .asc⟩, []⟩, none⟩] } := by decide +kernel

end Silmaril.SQLite.Relational.Resolved.Projection
