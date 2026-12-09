module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeMergeResult.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeResult

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab

/-- Concrete readback of the lower result root after the production merge. -/
theorem merge_result_root_get (st : Store) (base : Nat) (t : IValType)
    (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b) :
    (st.merge a b (.valtype t)).get (st.find a) = .valtype t :=
  Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeResult.merge_result_root_get
    st base t hi a b hba hbb ha hb hlt

end Silmaril.Wasm.Wax.Full.Decompile.Param
