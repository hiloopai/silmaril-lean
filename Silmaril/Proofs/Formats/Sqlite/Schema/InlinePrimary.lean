module

public import Silmaril.Formats.Sqlite.Schema.InlinePrimary.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.InlinePrimary

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.InlinePrimary
open Silmaril.SQLite.Relational.Resolved

variable {format : Nat} {row : Integrity.SchemaRow} {cols : Columns}
  (e : Elaboration format row cols) (L : Language)

private theorem exhaust {n : Nat} (p : Inline n) : p ∈ alternatives n := by
  rw [alternatives, List.mem_flatMap]
  refine ⟨p.position, List.mem_finRange _, ?_⟩
  rcases p with ⟨_, _ | _, _ | _⟩ <;> simp

theorem source_iff (p : Inline cols.length) :
    p.sql row.name cols = row.sql ↔ p = e.primary := by
  have h : p ∈ matching row cols ↔ p.sql row.name cols = row.sql := by
    simp [matching, exhaust]
  rw [← h, e.sole, List.mem_singleton]

theorem wf : (e.table L).WF where
  names := e.names
  types := fun i => by
    change TypeValid (cols.get i).type
    cases (cols.get i).type
    trivial
  supplied := ⟨e.primary.position, rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied _⟩
  layout := by
    change Layout.Valid (e.table L) (e.primary.layout cols)
    unfold Inline.layout
    split
    · exact .clustered _ (fun _ _ => rfl)
    · split
      · rename_i h
        exact .alias _ _ rfl h.1
      · rename_i h
        refine .indexed _ (fun _ _ => rfl) ?_
        intro _ integer
        change e.primary.direction = .desc
        cases hd : e.primary.direction
        · exact (h ⟨integer, hd⟩).elim
        · rfl

theorem primaryKey : (e.table L).primaryKey? = some e.primary.key := by
  cases ht : e.primary.tree
  · by_cases h : (cols.get e.primary.position).type.canAliasRowId = true ∧ e.primary.direction = .asc
    · simp only [Table.primaryKey?, Elaboration.table, Inline.layout, ht, ite_eq_left h]
      simp only [Table.collation, (e.plain _).2, Option.getD_none, Inline.key, h.2]
    · simp only [Table.primaryKey?, Elaboration.table, Inline.layout, ht, ite_eq_right h, Option.map_some]
  · simp only [Table.primaryKey?, Elaboration.table, Inline.layout, ht]

include e in
private theorem owner_names (idx : ConstraintIndex cols.length) :
    [nameKey "sqlite_schema", nameKey "sqlite_master", nameKey row.name, nameKey (idx.name row.name)].Nodup := by
  have free : ¬ ("sqlite_".toList <+: nameKey row.name) := of_decide_eq_false e.ordinary.2
  have avoid (k : List Char) (h : "sqlite_".toList <+: k) : k ≠ nameKey row.name :=
    fun same => free (same ▸ h)
  have h1 := avoid (nameKey "sqlite_schema") (by decide +kernel)
  have h2 := avoid (nameKey "sqlite_master") (by decide +kernel)
  -- Autoindex names share the reserved prefix but start with sqlite_a.
  have k : ∃ rest, nameKey (idx.name row.name) = "sqlite_a".toList ++ rest := by
    refine ⟨nameKey ("utoindex_" ++ row.name ++ "_" ++ toString (idx.slot + 1)), ?_⟩
    simp only [ConstraintIndex.name, nameKey, String.toList_append, List.map_append, List.append_assoc]
    rfl
  obtain ⟨tail, hk⟩ := k
  have h3 := avoid (nameKey (idx.name row.name)) (by rw [hk]; exact ⟨'a' :: tail, rfl⟩)
  have different (xs : List Char) (h : xs.getD 7 ' ' ≠ 'a') : xs ≠ nameKey (idx.name row.name) :=
    fun he => h (congrArg (fun ys => ys.getD 7 ' ') (he.trans hk))
  have h4 := different (nameKey "sqlite_schema") (by decide +kernel)
  have h5 := different (nameKey "sqlite_master") (by decide +kernel)
  have h6 : nameKey "sqlite_schema" ≠ nameKey "sqlite_master" := by decide +kernel
  simp [h1, h2, Ne.symm h3, h4, h5, h6]

theorem fragmentWF : (e.fragment L).WF where
  tables := by intro _ hx; cases List.mem_singleton.mp hx; exact wf e L
  roles := by intro _ hx; cases List.mem_singleton.mp hx; exact e.ordinary.2
  createdNames := by
    intro _ hx
    cases List.mem_singleton.mp hx
    exact fun _ h => (List.not_mem_nil h).elim
  views := by simp [Elaboration.fragment]
  virtuals := by simp [Elaboration.fragment]
  triggerNames := fun _ h => (List.not_mem_nil h).elim
  triggers := by simp [Elaboration.fragment]
  names := by
    have full := owner_names e ⟨0, e.primary.key⟩
    have short := full.take (i := 3)
    simp only [Elaboration.fragment, Relations.entries, Table.entries, Table.indexes, Elaboration.table, Inline.layout]
    cases e.primary.tree <;> simp only []
    · split <;> first | exact short | exact full
    · exact short

end Silmaril.Proofs.Formats.Sqlite.Schema.InlinePrimary
