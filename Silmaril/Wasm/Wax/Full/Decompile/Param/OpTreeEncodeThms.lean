module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeInstrs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encInstrs_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encInstrs_tree t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
