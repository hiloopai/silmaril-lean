module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeElabBinStep.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinStep

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Readback of old store cells after the production integer binary merge. -/
theorem merge_get_old (st : Store) (base : Nat) (t : IValType)
    (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b)
    (hbase : base ≤ st.nodes.size)
    (i : Nat) (hi_old : i < base) :
    (st.merge a b (.valtype t)).get i = st.get i :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeElabBinStep.merge_get_old
    st base t hi a b hba hbb ha hb hlt hbase i hi_old

end Silmaril.Wasm.Wax.Full.Decompile.Param
