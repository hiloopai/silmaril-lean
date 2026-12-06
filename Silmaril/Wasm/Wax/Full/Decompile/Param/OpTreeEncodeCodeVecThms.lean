module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeThms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeCodeVec

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The first module-encoder vector guard: the singleton tree function's code
entry is wrapped with the canonical one-element vector prefix. -/
theorem encCodeVec_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encVec encCode (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU ([0] ++ body).length ++ ([0] ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeCodeVec.encCodeVec_tree_eq t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
