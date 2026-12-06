module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Binaryen.Exe.EncodeCodeGuardThms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeCode

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encCode_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧
      encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encCode_tree_eq t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
