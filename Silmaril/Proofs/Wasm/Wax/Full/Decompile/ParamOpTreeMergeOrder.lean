module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeMergeOrder.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeOrder

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Allocation ranges and adjacent `StoreInv` regions derive the strict root ordering needed by
an integer binary merge. No root-order premise is retained. -/
theorem strict_root_order_of_ranges (st1 st2 : Store) (base base' : Nat) (t : IValType)
    (hi1 : StoreInv st1 base t) (hi2 : StoreInv st2 base' t)
    (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?)
    (a b : Cell) (ha : base ≤ a) (hcross : a < base') (hb : base' ≤ b)
    (_hast1 : a < st1.nodes.size) (hast2 : a < st2.nodes.size)
    (hbst2 : b < st2.nodes.size) :
    st2.find a < st2.find b := by
  have hi2' := inv_widen st1 st2 base base' t hbb hi1 hi2 hagree
  have ⟨_, hfa, _⟩ := find_bounds st2 base t hi2' a ha hast2
  have ⟨hfb, _, _⟩ := find_bounds st2 base' t hi2 b hb hbst2
  exact lt_of_le_of_lt hfa (lt_of_lt_of_le hcross hfb)

/-- Composes adjacent-region invariants, derives strict root order from allocation ranges, and
then applies the production merge invariant. -/
theorem merge_inv_of_ranges (st1 st2 : Store) (base base' : Nat) (t : IValType)
    (hi1 : StoreInv st1 base t) (hi2 : StoreInv st2 base' t)
    (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?)
    (a b : Cell) (ha : base ≤ a) (hcross : a < base') (hb : base' ≤ b)
    (hast1 : a < st1.nodes.size) (hast2 : a < st2.nodes.size)
    (hbst2 : b < st2.nodes.size) :
    StoreInv (st2.merge a b (.valtype t)) base t ∧
      (st2.merge a b (.valtype t)).nodes.size = st2.nodes.size ∧
      (∀ i, i < base → (st2.merge a b (.valtype t)).nodes[i]? = st2.nodes[i]?) := by
  have hi2' := inv_widen st1 st2 base base' t hbb hi1 hi2 hagree
  have hlt := strict_root_order_of_ranges st1 st2 base base' t hi1 hi2 hbb hagree a b ha hcross hb
    hast1 hast2 hbst2
  exact merge_inv st2 base t hi2' a b ha (le_trans hbb hb) hast2 hbst2 hlt

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeOrder
