module

public import Silmaril.Semantics.FunctionBag.Footprint.Defs
public import Silmaril.Semantics.FunctionBag.Thms
public import Silmaril.Semantics.Footprint.Thms
import Silmaril.Proofs.Semantics.FunctionBag.Footprint.Basic

@[expose] public section
namespace Silmaril.Semantics.FunctionBag

/-- A canonical key records exactly a name returned by the adapter for a
member's body. Every member is still present in the footprint's shape. -/
theorem Bag.mem_footprint_definitions {ABI Effect Body Residual : Type} {s : Shape ABI Effect}
    (bag : Bag s Body Residual) (key : FunctionId → Body → Option String) (d : DefinitionKey) :
    d ∈ (bag.footprint key).definitions ↔
      ∃ h : d.member ∈ s.members, key d.member (bag.body ⟨d.member, h⟩) = some d.symbol :=
  Footprint.Proofs.mem_footprint_definitions bag key d

namespace Footprint

@[simp] theorem rows_ofRows {ABI Effect : Type} (view : Rows ABI Effect) :
    (ofRows view).rows = view := rfl

@[simp] theorem ofRows_rows {ABI Effect : Type} (view : Footprint ABI Effect) :
    ofRows view.rows = view := rfl

theorem mem_symbols_iff_support {ABI Effect : Type} (view : Footprint ABI Effect) (key : String) :
    key ∈ view.symbols ↔ key ∈ view.keys.support :=
  Proofs.mem_symbols_iff_support view key

theorem Disjoint.keys_disjoint {ABI Effect : Type} {left right : Footprint ABI Effect}
    (disjoint : left.Disjoint right) : left.keys.Disjoint right.keys :=
  Proofs.keys_disjoint disjoint

variable {ABI Effect Place : Type} [DecidableEq ABI] [DecidableEq Effect]
variable {left right upper : Footprint ABI Effect}

/-- The merged view is below exactly the common upper bounds of its inputs. -/
theorem merge_subset_iff :
    (left.merge right).Subset upper ↔ left.Subset upper ∧ right.Subset upper :=
  Proofs.merge_subset_iff

/-- Valid inputs have a compatible local join exactly when they admit a valid
common upper bound of their observed rows. -/
theorem compatible_iff (lv : left.Valid) (rv : right.Valid) :
    left.Compatible right ↔ ∃ upper, upper.Valid ∧ left.Subset upper ∧ right.Subset upper :=
  Proofs.compatible_iff lv rv

theorem join?_isSome_iff : (left.join? right).isSome ↔ left.Compatible right := by
  simp only [join?, Option.isSome_map, Silmaril.Semantics.Footprint.Rows.join?_isSome_iff, Compatible]

theorem Join.valid (joined : Join left right) : joined.view.Valid :=
  joined.compatible.2.2

/-- A disjoint pair has no compatible binding from its left imports to its
right exports. The same statement with the operands exchanged covers the
opposite direction. -/
theorem Disjoint.no_cross_binding (disjoint : left.Disjoint right) {b : Binding ABI Effect}
    (fromLeft : b.required ∈ left.shape.imports) (fromRight : b.offered ∈ right.shape.exports) :
    ¬ b.Compatible (left.merge right).shape :=
  Proofs.no_cross_binding disjoint fromLeft fromRight

/-- The checker returns exactly the valid flattened witness for the proposed
bindings and placement. Proof fields are irrelevant to this equality. -/
theorem Join.link?_eq_some_iff {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    [DecidablePred policy.permits] {placement : Place} {bindings : List (Binding ABI Effect)}
    [Decidable (policy.placed placement bindings)] {linked : Linked joined policy} :
    joined.link? policy placement bindings = some linked ↔
      linked.witness.bindings = bindings ∧ linked.witness.placement = placement :=
  Proofs.link?_eq_some_iff

theorem Linked.dispatch_allowed {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    (linked : Linked joined policy) {caller : FunctionId} {move : Transfer}
    (allowed : joined.view.shape.Allows caller move) :
    linked.view.shape.Allows caller (linked.witness.dispatch move) :=
  linked.witness.dispatch_allowed joined.valid.1 allowed

/-- A selected cross-bag binding supplies the named ports. An application
supplies the role and phase checks for its own interpretation of the link. -/
theorem Linked.resolution {joined : Join left right} {policy : LinkPolicy ABI Effect Place}
    {Role Phase : Type*}
    {resolutionPolicy : Silmaril.Semantics.Footprint.ResolutionPolicy String Role Phase
      (Binding ABI Effect)} {phase : Phase} {consumer provider : Role} {binding : Binding ABI Effect}
    (linked : Linked joined policy) (selected : binding ∈ linked.witness.bindings)
    (required : binding.required ∈ left.shape.imports)
    (offered : binding.offered ∈ right.shape.exports)
    (roles : resolutionPolicy.roles phase consumer provider)
    (permitted : resolutionPolicy.permits phase consumer provider binding.required.symbol binding) :
    Silmaril.Semantics.Footprint.Resolution resolutionPolicy phase consumer provider
      left.keys right.keys binding.required.symbol binding :=
  ⟨⟨binding.required, required, rfl⟩,
    ⟨binding.offered, offered, (linked.witness.checked.2 binding selected).2.2.2.1.symm⟩,
    roles, permitted⟩

end Footprint
end Silmaril.Semantics.FunctionBag
