module

public import Silmaril.Semantics.FunctionBag.Atomic.Defs
import Silmaril.Proofs.Semantics.FunctionBag.Atomic

public section

namespace Silmaril.Semantics.FunctionBag

variable {ABI Effect B R : Type} {s : Shape ABI Effect}

theorem Shape.slice_valid (valid : s.Valid) {members : List FunctionId}
    (unique : members.Nodup) : (s.slice members).Valid :=
  Proofs.slice_valid valid unique

theorem Shape.ownerSlice_valid (valid : s.Valid) (owner : Nat) : (s.ownerSlice owner).Valid :=
  Shape.slice_valid valid (valid.1.filter _)

theorem Shape.singleton_valid (valid : s.Valid) (f : FunctionId) : (s.singleton f).Valid :=
  Shape.slice_valid valid (by simp)

theorem Shape.wire_in_slice_or_outgoing (s : Shape ABI Effect) (members : List FunctionId)
    (w : Wire) : (w ∈ s.wires ∧ w.caller ∈ members) ↔
      w ∈ (s.slice members).wires ∨ w ∈ s.outgoingWires members := by
  by_cases inside : w.target ∈ members <;>
    simp [Shape.slice, Shape.outgoingWires, inside]

theorem Shape.mem_danglingImports_iff (s : Shape ABI Effect) (i : Import ABI Effect) :
    i ∈ s.danglingImports ↔ i ∈ s.imports ∧ ∃ f, i.cut.target = some f ∧ f ∉ s.members := by
  cases h : i.cut.target <;> simp [Shape.danglingImports, h]

@[simp] theorem Bag.singleton_body (bag : Bag s B R) (f : {f // f ∈ s.members}) :
    (bag.singleton f).singletonBody = bag.body f := rfl

theorem Bag.singleton_decomposition {sig : Function.Signature}
    (bag : Bag s sig.Body R) (identify : FunctionId → sig.Internal)
    (f : {f // f ∈ s.members}) (name : sig.Internal) (row : sig.Body) :
    (bag.singleton f).decomposition identify name row ↔
      identify f.val = name ∧ bag.body f = row :=
  Proofs.singleton_decomposition bag identify f name row

/-- Validity locates each original port and makes its name unique within its
direction. The witness restores the full wire list and exact port order. -/
theorem Shape.recompose_singletons (valid : s.Valid) :
    s.wiring.recompose (fun f => s.singleton f.val) = s := Proofs.recompose_singletons valid

theorem Bag.recompose_singletons (bag : Bag s B R) (valid : s.Valid) :
    cast (congrArg (fun cut => Bag cut B R) (Shape.recompose_singletons valid))
      (Bag.recompose s.wiring (fun f => s.singleton f.val) bag.singleton
        (fun f => List.mem_singleton_self f.val) bag.residual) = bag :=
  Proofs.recompose_bag_singletons bag valid

end Silmaril.Semantics.FunctionBag
