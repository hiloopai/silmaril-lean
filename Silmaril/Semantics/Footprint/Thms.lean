module

public import Silmaril.Semantics.Footprint.Defs
import Silmaril.Proofs.Semantics.Footprint.Basic

@[expose] public section
namespace Silmaril.Semantics.Footprint

theorem relOn_mono {Source Target LeftView RightView : Type*}
    (observeSource : Source → LeftView) (observeTarget : Target → RightView)
    {r s : SetRel LeftView RightView} (h : r ⊆ s) :
    relOn observeSource observeTarget r ⊆ relOn observeSource observeTarget s :=
  Set.preimage_mono h

theorem Keys.merge_subset_iff {Key : Type*} {left right upper : Keys Key} :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper :=
  Keys.Proofs.merge_subset_iff

theorem Keys.disjoint_iff_no_shared {Key : Type*} {left right : Keys Key} :
    left.Disjoint right ↔ ∀ key, key ∉ left.Shared right :=
  ⟨fun h k hk => h k hk.1 hk.2, fun h k hl hr => h k ⟨hl, hr⟩⟩

theorem Keys.shared_of_requirement_export {Key : Type*} {left right : Keys Key} {key : Key}
    (required : key ∈ left.requirements) (offered : key ∈ right.exports) :
    key ∈ left.Shared right :=
  ⟨Or.inr required, Or.inl (Or.inr offered)⟩

theorem Resolution.shared {Key Role Phase Receipt : Type*}
    {policy : ResolutionPolicy Key Role Phase Receipt} {phase : Phase} {consumer provider : Role}
    {left right : Keys Key} {key : Key} {receipt : Receipt}
    (resolved : Resolution policy phase consumer provider left right key receipt) :
    key ∈ left.Shared right :=
  Keys.shared_of_requirement_export resolved.required resolved.offered

namespace Rows

theorem mem_mergeRows {Row : Type*} [DecidableEq Row] {row : Row} {l r : List Row} :
    row ∈ mergeRows l r ↔ row ∈ l ∨ row ∈ r :=
  Proofs.mem_mergeRows

theorem nodup_map_mergeRows {Row Key : Type*} [DecidableEq Row] {l r u : List Row}
    (key : Row → Key) (hl : (l.map key).Nodup) (hr : (r.map key).Nodup)
    (hu : (u.map key).Nodup) (lu : l ⊆ u) (ru : r ⊆ u) :
    ((mergeRows l r).map key).Nodup :=
  Proofs.nodup_map_mergeRows key hl hr hu lu ru

variable {Member Definition Requirement Export Wire Resource : Type*}

variable [DecidableEq Member] [DecidableEq Definition] [DecidableEq Requirement]
  [DecidableEq Export] [DecidableEq Wire] [DecidableEq Resource]
variable {left right upper : Rows Member Definition Requirement Export Wire Resource}
variable {valid : Rows Member Definition Requirement Export Wire Resource → Prop}

/-- The union has precisely the common upper bounds of its two operands. -/
theorem merge_subset_iff :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper :=
  Proofs.merge_subset_iff (left := left) (right := right) (upper := upper)

/-- For a merge-closed profile, two valid views have a valid least upper
bound exactly when they have any valid common upper bound. -/
theorem compatible_iff (closed : MergeClosed valid) (lv : valid left) (rv : valid right) :
    Compatible valid left right ↔ ∃ upper, valid upper ∧ left.Subset upper ∧ right.Subset upper :=
  Proofs.compatible_iff (left := left) (right := right) closed lv rv

theorem join?_isSome_iff [DecidablePred valid] :
    (join? valid left right).isSome ↔ Compatible valid left right := by
  by_cases h : Compatible valid left right <;> simp [join?, h]

theorem Join.view_valid (joined : Join valid left right) : valid joined.view :=
  joined.compatible.2.2

end Rows
end Silmaril.Semantics.Footprint
