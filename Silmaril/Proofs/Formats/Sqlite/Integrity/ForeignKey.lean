module
public import Silmaril.Formats.Sqlite.Integrity.ForeignKey.Defs
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Proofs.Formats.Sqlite.Integrity

open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Integrity

theorem mem_tablesOf {objects : List Object} {table : Object × TableDef}
    (h : table ∈ tablesOf objects) : table.1 ∈ objects ∧ table.1.table? = some table.2 := by
  simp only [tablesOf, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨object, mem, definition, found, rfl⟩ := h
  exact ⟨mem, found⟩

/-- With distinct names, a table object is determined by its folded name. -/
theorem tablesOf_unique {objects : List Object}
    (names : (objects.map fun object => nameKey object.row.name).Nodup)
    {a b : Object × TableDef} (ha : a ∈ tablesOf objects) (hb : b ∈ tablesOf objects)
    (same : nameKey a.1.row.name = nameKey b.1.row.name) : a = b := by
  obtain ⟨memA, foundA⟩ := mem_tablesOf ha
  obtain ⟨memB, foundB⟩ := mem_tablesOf hb
  have objectEq : a.1 = b.1 := List.inj_on_of_nodup_map names memA memB same
  rw [objectEq, foundB] at foundA
  exact Prod.ext objectEq (Option.some.inj foundA).symm

theorem mem_relational {db : Database} {objects : List Object}
    (names : (objects.map fun object => nameKey object.row.name).Nodup)
    (name : String) (rows : List (List Value)) :
    rows ∈ relational db objects name ↔
      ∃ table ∈ tablesOf objects, SameName table.1.row.name name ∧
        rows = (tableRows db table).map Row.values := by
  simp only [Option.mem_def, relational, Option.map_eq_some_iff, SameName]
  constructor
  · rintro ⟨table, found, rfl⟩
    exact ⟨table, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, rfl⟩
  · rintro ⟨table, mem, same, rfl⟩
    have isSome : ((tablesOf objects).find?
        fun t => nameKey t.1.row.name == nameKey name).isSome := by
      rw [List.find?_isSome]; exact ⟨table, mem, by simpa using same⟩
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.mp isSome
    refine ⟨table, ?_, rfl⟩
    rw [hfound]
    congr
    have key : nameKey found.1.row.name = nameKey name := by
      simpa using List.find?_some hfound
    exact tablesOf_unique names (List.mem_of_find?_eq_some hfound) mem (key.trans same.symm)

theorem foreignKeysHold_iff_inclusion (db : Database) (objects : List Object)
    (names : (objects.map fun object => nameKey object.row.name).Nodup) :
    ForeignKeysHold db objects ↔
      ∀ table ∈ tablesOf objects, ∀ key ∈ table.2.foreignKeys,
        Inclusion (relational db objects) table.1.row.name key.column key.parent
          key.parentColumn := by
  unfold ForeignKeysHold Inclusion ForeignKey.Satisfied
  simp only [mem_relational names]
  constructor
  · rintro hold table mem key keyMem rows ⟨child, childMem, same, rfl⟩ row rowMem value
      valueMem notNull
    obtain ⟨r, rMem, rfl⟩ := List.mem_map.mp rowMem
    have childEq := tablesOf_unique names childMem mem same
    subst childEq
    obtain ⟨parent, parentMem, parentSame, parentRow, parentRowMem, found⟩ :=
      hold child mem key keyMem r rMem value valueMem notNull
    exact ⟨_, ⟨parent, parentMem, parentSame, rfl⟩, parentRow.values,
      List.mem_map.mpr ⟨parentRow, parentRowMem, rfl⟩, found⟩
  · rintro inclusion table mem key keyMem row rowMem value valueMem notNull
    obtain ⟨_, ⟨parent, parentMem, same, rfl⟩, values, valuesMem, found⟩ :=
      inclusion table mem key keyMem _ ⟨table, mem, rfl, rfl⟩ row.values
        (List.mem_map.mpr ⟨row, rowMem, rfl⟩) value valueMem notNull
    obtain ⟨parentRow, parentRowMem, rfl⟩ := List.mem_map.mp valuesMem
    exact ⟨parent, parentMem, same, parentRow, parentRowMem, found⟩

end Silmaril.Proofs.Formats.Sqlite.Integrity
