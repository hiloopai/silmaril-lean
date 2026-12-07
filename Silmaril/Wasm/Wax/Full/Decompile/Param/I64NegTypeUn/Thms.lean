module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64NegTypeUn.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64NegTypeUn

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

theorem typeUnOp_neg_numeric_root (env : ModuleEnv) (s : State) (lop : Loc)
    (v : InferredType)
    (hs : s.store = { nodes := #[.root (.valtype ⟨.i64, none⟩), .root v] })
    (hv : v = .number ∨ v = .largeInt) :
    ((typeUnOp ⟨.neg, lop⟩ 1).run env).run s = .ok (1, s) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.typeUnOp_neg_numeric_root env s lop v hs hv

end Silmaril.Wasm.Wax.Full.Decompile.Param
