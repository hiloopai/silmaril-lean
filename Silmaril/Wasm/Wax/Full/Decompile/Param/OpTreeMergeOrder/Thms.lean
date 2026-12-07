module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeMergeOrder.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeOrder

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Strict root ordering from adjacent allocation ranges. -/
theorem strict_root_order_of_ranges (st1 st2 : Store) (base base' : Nat) (t : IValType)
    (hi1 : StoreInv st1 base t) (hi2 : StoreInv st2 base' t)
    (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?)
    (a b : Cell) (ha : base ≤ a) (hcross : a < base') (hb : base' ≤ b)
    (hast1 : a < st1.nodes.size) (hast2 : a < st2.nodes.size)
    (hbst2 : b < st2.nodes.size) : st2.find a < st2.find b :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeOrder.strict_root_order_of_ranges
    st1 st2 base base' t hi1 hi2 hbb hagree a b ha hcross hb hast1 hast2 hbst2

/-- Merge invariant with root ordering derived from adjacent allocation ranges. -/
theorem merge_inv_of_ranges (st1 st2 : Store) (base base' : Nat) (t : IValType)
    (hi1 : StoreInv st1 base t) (hi2 : StoreInv st2 base' t)
    (hbb : base ≤ base')
    (hagree : ∀ i, i < base' → st2.nodes[i]? = st1.nodes[i]?)
    (a b : Cell) (ha : base ≤ a) (hcross : a < base') (hb : base' ≤ b)
    (hast1 : a < st1.nodes.size) (hast2 : a < st2.nodes.size)
    (hbst2 : b < st2.nodes.size) :
    StoreInv (st2.merge a b (.valtype t)) base t ∧
      (st2.merge a b (.valtype t)).nodes.size = st2.nodes.size ∧
      (∀ i, i < base → (st2.merge a b (.valtype t)).nodes[i]? = st2.nodes[i]?) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeOrder.merge_inv_of_ranges
    st1 st2 base base' t hi1 hi2 hbb hagree a b ha hcross hb hast1 hast2 hbst2

end Silmaril.Wasm.Wax.Full.Decompile.Param
