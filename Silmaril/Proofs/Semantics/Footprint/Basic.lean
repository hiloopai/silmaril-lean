module

public import Silmaril.Semantics.Footprint.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Tauto

public section
namespace Silmaril.Semantics.Footprint

theorem Keys.Proofs.merge_subset_iff {Key : Type*} {left right upper : Keys Key} :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper := by
  simp only [Subset, merge, Set.union_subset_iff]
  tauto

namespace Rows.Proofs

theorem mem_mergeRows {Row : Type*} [DecidableEq Row] {row : Row} {l r : List Row} :
    row ∈ mergeRows l r ↔ row ∈ l ∨ row ∈ r := by
  by_cases h : row ∈ l <;> simp [mergeRows, h]

private theorem mergeRows_subset_iff {Row : Type*} [DecidableEq Row] {l r u : List Row} :
    mergeRows l r ⊆ u ↔ l ⊆ u ∧ r ⊆ u := by
  constructor
  · intro h
    exact ⟨fun _ hx => h (mem_mergeRows.mpr (.inl hx)),
      fun _ hx => h (mem_mergeRows.mpr (.inr hx))⟩
  · rintro ⟨hl, hr⟩ _ hx
    exact (mem_mergeRows.mp hx).elim (fun h => hl h) (fun h => hr h)

theorem merge_subset_iff {Member Definition Requirement Export Wire Resource : Type*}
    [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
    [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]
    {left right upper : Rows Member Definition Requirement Export Wire Resource} :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper := by
  simp only [Subset, merge, mergeRows_subset_iff]
  tauto

theorem nodup_map_mergeRows {Row Key : Type*} [DecidableEq Row] {l r u : List Row}
    (key : Row → Key) (hl : (l.map key).Nodup) (hr : (r.map key).Nodup)
    (hu : (u.map key).Nodup) (lu : l ⊆ u) (ru : r ⊆ u) :
    ((mergeRows l r).map key).Nodup := by
  rw [mergeRows, List.map_append, List.nodup_append]
  refine ⟨hl, hr.sublist (List.filter_sublist.map _), ?_⟩
  intro a ha b hb eq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hyr, hynl⟩ := List.mem_filter.mp hy
  have same := List.inj_on_of_nodup_map hu (lu hx) (ru hyr) eq
  exact (of_decide_eq_true hynl) (same ▸ hx)

theorem compatible_iff {Member Definition Requirement Export Wire Resource : Type*}
    [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
    [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]
    {left right : Rows Member Definition Requirement Export Wire Resource}
    {valid : Rows Member Definition Requirement Export Wire Resource → Prop}
    (closed : MergeClosed valid) (lv : valid left) (rv : valid right) :
    Compatible valid left right ↔ ∃ upper, valid upper ∧ left.Subset upper ∧ right.Subset upper := by
  constructor
  · intro h
    have refl : (left.merge right).Subset (left.merge right) := by simp [Subset]
    exact ⟨left.merge right, h.2.2, (merge_subset_iff (left := left) (right := right)).mp refl⟩
  · rintro ⟨_, uv, lu, ru⟩
    exact ⟨lv, rv, closed lv rv uv lu ru⟩

end Rows.Proofs
end Silmaril.Semantics.Footprint
