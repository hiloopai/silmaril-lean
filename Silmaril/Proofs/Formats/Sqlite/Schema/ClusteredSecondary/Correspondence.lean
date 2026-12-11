module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Correspondence.Defs
public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Thms
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits}
  {s : Integrity.WholeImage.Snapshot file limits} (b : Binding s)
  (rows : List Clustered.Row) (actual : List (List Value))

theorem aggregate_iff :
    actual.Perm (rows.map b.project) ↔ actual.length = rows.length ∧
      ∀ xs ∈ rows.map b.project, (rows.map b.project).count xs ≤ actual.count xs := by
  constructor
  · exact fun h => ⟨by simpa using h.length_eq, fun xs _ => (h.count_eq xs).ge⟩
  · rintro ⟨len, lower⟩
    have incl : (rows.map b.project).Subperm actual := List.subperm_ext_iff.mpr lower
    exact (incl.perm_of_length_le (by simp [len])).symm

theorem projected_nodup (unique : Clustered.UniqueKeys rows) :
    (rows.map b.project).Nodup := by
  unfold Clustered.UniqueKeys List.Nodup at unique
  unfold List.Nodup
  rw [List.pairwise_map] at unique ⊢
  refine unique.imp ?_
  intro r t ne he
  have pk := congrArg (fun xs => (b.plan.gather? xs).bind Integrity.entryOf) he
  rw [b.recover_pk _ r rfl, b.recover_pk _ t rfl, r.reconstruction.2.2.2,
    t.reconstruction.2.2.2] at pk
  exact ne (Option.some.inj pk)

theorem membership_iff (unique : Clustered.UniqueKeys rows) :
    actual.Perm (rows.map b.project) ↔
      actual.length = rows.length ∧ ∀ r ∈ rows, b.project r ∈ actual := by
  constructor
  · intro h
    exact ⟨by simpa using h.length_eq, fun r hr => h.symm.subset (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩
  · rintro ⟨len, all⟩
    have incl : rows.map b.project ⊆ actual := by
      intro xs hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact all r hr
    exact (((projected_nodup b rows unique).subperm incl).perm_of_length_le (by simp [len])).symm

end Silmaril.Proofs.Formats.Sqlite.Schema.ClusteredSecondary
