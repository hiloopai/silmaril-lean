module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthThms
public import Silmaril.Wasm.Binary.Core.Readback.Thms
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeGrammar

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binary.Core.Decode
open Silmaril.Wasm.Binaryen.Exe

/-- The canonical empty-local vector emitted for an operator-tree function. -/
theorem encLocals_empty_ok : encLocals ([] : List Silmaril.Wasm.ValType) = .ok [0] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encLocals_empty_ok

/-- The canonical code-entry bytes of an operator-tree function, together with
their Core grammar witness and the existing `readCode` readback.  The size
premise is a sufficient encoder guard. -/
theorem encCode_tree_readback (t : Silmaril.Wasm.IntType) (e : OpTree)
    (hsize : instrBound e + 2 < 2 ^ 32) :
    ∃ body, encExpr (e.code t) = .ok body ∧ body.length ≤ instrBound e + 1 ∧
      encCode (Silmaril.Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] (e.code t)) =
        .ok (encU ([0] ++ body).length ++ ([0] ++ body)) ∧
      Code Forms.all (encU ([0] ++ body).length ++ ([0] ++ body))
        ([], e.code t) ∧
      ReadsBack readCode (encU ([0] ++ body).length ++ ([0] ++ body))
        ([], e.code t) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encCode_tree_readback t e hsize

end Silmaril.Wasm.Wax.Full.Decompile.Param
