module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegTypeUn.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- `typeUnOp`'s production unary-negation arm preserves a concrete numeric operand cell.
The two-root store and numeric classification are explicit. -/
theorem typeUnOp_neg_numeric_root (env : ModuleEnv) (s : State) (lop : Loc)
    (v : InferredType)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] })
    (hv : v = .number ∨ v = .largeInt) :
    ((typeUnOp ⟨.neg, lop⟩ 1).run env).run s = .ok (1, s) := by
  have hget : ((getT 1).run env).run s = .ok (v, s) := by
    cases s with
    | mk store locals labels returns reachable uninit holes blockArgs seqUninit replayed unfilled =>
      change store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] } at hs
      subst store
      rcases hv with rfl | rfl
      · change Except.ok (InferredType.number, _) = _
        rfl
      · change Except.ok (InferredType.largeInt, _) = _
        rfl
  unfold typeUnOp
  simp only [ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, bind]
  have hget' : getT 1 env s = .ok (v, s) := hget
  rw [hget']
  rcases hv with rfl | rfl <;> rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
