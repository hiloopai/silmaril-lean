module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabBinStep.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinStep

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Merging two typed integer operand cells preserves `Store.get` for every old cell below the
fresh tree base. The binary elaboration step uses `merge_inv`, whose strict root-order premise is
provided by the left-cell/right-cell ordering. -/
theorem merge_get_old (st : Store) (base : Nat) (t : IValType)
    (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b)
    (hbase : base ≤ st.nodes.size)
    (i : Nat) (hi_old : i < base) :
    (st.merge a b (.valtype t)).get i = st.get i := by
  obtain ⟨hi', hsize, hpref⟩ :=
    merge_inv st base t hi a b hba hbb ha hb hlt
  have hcm : i < (st.merge a b (.valtype t)).nodes.size := by
    rw [hsize]
    exact lt_of_lt_of_le hi_old hbase
  have hcs : i < st.nodes.size := lt_of_lt_of_le hi_old hbase
  apply get_prefix (st.merge a b (.valtype t)) st hi'.1 i hcm hcs
  intro j hj
  exact hpref j (lt_of_le_of_lt hj hi_old)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinStep
