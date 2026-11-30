module

public import Silmaril.Semantics.GraphFootprint.FunctionBag.Defs
public import Silmaril.Semantics.GraphFootprint.Thms

public section
namespace Silmaril.Semantics.GraphFootprint.Proofs

open FunctionBag (Footprint LinkWitness LinkPolicy)

variable {ABI Effect Place : Type} [DecidableEq ABI] [DecidableEq Effect]

def receipt (b : FunctionBag.Binding ABI Effect) :
    Binding (FunctionBag.Import ABI Effect) (FunctionBag.Export ABI Effect) := (b.required, b.offered)

theorem apply_bag_eq (view : Footprint ABI Effect) {policy : LinkPolicy ABI Effect Place}
    (w : LinkWitness view.shape policy) :
    bagPorts.apply view.rows (w.bindings.map receipt) = (view.flatten w).rows := by
  have imports : bagPorts.remaining view.rows (w.bindings.map receipt) = w.remaining := by
    unfold Ports.remaining LinkWitness.remaining
    apply List.filter_congr
    intro i _
    rw [Ports.consumed, List.any_map, ← List.isSome_find?, Option.not_isSome]
    rfl
  have exports : view.rows.exports.filter (fun e =>
      !(bagPorts.hideExport w.remaining e &&
        (w.bindings.map receipt).any fun b => decide (b.2 = e))) = w.flatten.exports := by
    unfold LinkWitness.flatten
    apply List.filter_congr
    intro e _
    cases ingress : e.cut.fromSite with
    | none => simp [bagPorts, ingress]
    | some site =>
      have selected : (w.bindings.any fun b => decide (b.offered = e)) =
          w.bindings.any (fun b => b.offered == e) :=
        List.any_congr rfl (fun b => (Bool.beq_eq_decide_eq b.offered e).symm)
      simp only [bagPorts, ingress, List.any_map, Function.comp_def, receipt,
        Bool.not_and, Bool.not_not]
      exact congrArg (fun b => (w.remaining.any fun i => i.cut.fromSite == site) || !b) selected
  have wires : (w.bindings.map receipt).flatMap bagPorts.edges =
      w.bindings.map FunctionBag.Binding.wire := by
    rw [List.flatMap_map, List.map_eq_flatMap]
    rfl
  simp only [Ports.apply, imports, exports, wires]
  rfl

variable {left right : Footprint ABI Effect} {joined : Footprint.Join left right}
  {policy : LinkPolicy ABI Effect Place}

def bagWitness (linked : Footprint.Linked joined policy)
    (fromSides : ∀ b ∈ linked.witness.bindings, b.required ∈ left.shape.imports ∧
      b.offered ∈ right.shape.exports) :
    Witness bagPorts (fun rows => (Footprint.ofRows rows).Valid) left.rows right.rows where
  joined := ⟨joined.compatible⟩
  bindings := linked.witness.bindings.map receipt
  names := joined.valid.1.2.1
  singleUse := by
    rw [List.map_map]
    exact linked.witness.checked.1
  selects := by
    intro pair listed
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp listed
    have selects := fromSides b hb
    have checked := (linked.witness.checked.2 b hb).2.2
    exact ⟨selects.1, selects.2, checked.2.1,
      ⟨List.mem_singleton_self _, List.mem_singleton_self _, checked⟩⟩
  checked := by
    change (Footprint.ofRows (bagPorts.apply joined.view.rows
      (linked.witness.bindings.map receipt))).Valid
    rw [apply_bag_eq _ linked.witness, Footprint.ofRows_rows]
    exact linked.valid

theorem bagWitness_output (linked : Footprint.Linked joined policy)
    (fromSides : ∀ b ∈ linked.witness.bindings, b.required ∈ left.shape.imports ∧
      b.offered ∈ right.shape.exports) :
    (bagWitness linked fromSides).output = linked.view.rows :=
  apply_bag_eq _ linked.witness

theorem bag_link (linked : Footprint.Linked joined policy) {Role Phase : Type*}
    (resolutionPolicy : Silmaril.Semantics.Footprint.ResolutionPolicy String Role Phase
      (Binding (FunctionBag.Import ABI Effect) (FunctionBag.Export ABI Effect)))
    (phase : Phase) (consumer provider : Role) (roles : resolutionPolicy.roles phase consumer provider)
    (fromSides : ∀ b ∈ linked.witness.bindings, b.required ∈ left.shape.imports ∧
      b.offered ∈ right.shape.exports)
    (permits : ∀ b ∈ linked.witness.bindings,
      resolutionPolicy.permits phase consumer provider b.required.symbol (b.required, b.offered)) :
    ((left, right), linked.view) ∈ linkOn Footprint.rows
      (link bagPorts (fun rows => (Footprint.ofRows rows).Valid) resolutionPolicy phase consumer provider) := by
  refine ⟨bagWitness linked fromSides, ?_, (bagWitness_output linked fromSides).symm⟩
  intro pair listed
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp listed
  exact ⟨roles, permits b hb⟩

end Silmaril.Semantics.GraphFootprint.Proofs
