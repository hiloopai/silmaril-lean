module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeMergeResult.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeResult

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- After the production integer merge, the lower operand root contains the merged value type.
The strict root-order premise is the constructor-wise comparison used by `merge_inv`. -/
theorem merge_result_root_get (st : Store) (base : Nat) (t : IValType)
    (hi : StoreInv st base t) (a b : Cell)
    (hba : base ≤ a) (hbb : base ≤ b)
    (ha : a < st.nodes.size) (hb : b < st.nodes.size)
    (hlt : st.find a < st.find b) :
    (st.merge a b (.valtype t)).get (st.find a) = .valtype t := by
  obtain ⟨hi', hsize, _⟩ := merge_inv st base t hi a b hba hbb ha hb hlt
  have ⟨hbase, hle, _⟩ := find_bounds st base t hi a hba ha
  have hroot : st.find a < (st.merge a b (.valtype t)).nodes.size := by
    rw [hsize]
    exact Nat.lt_of_le_of_lt hle ha
  exact (find_bounds (st.merge a b (.valtype t)) base t hi' (st.find a) hbase hroot).2.2

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeMergeResult
