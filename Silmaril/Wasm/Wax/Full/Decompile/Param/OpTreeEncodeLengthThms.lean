module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeLengthDefs
public import Silmaril.Wasm.Binaryen.Exe.Encode
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeLength

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

theorem encInstrs_tree (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encInstrs_tree t e

theorem encInstrs_tree_bound (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encInstrs (e.code t) = .ok bs ∧ bs.length ≤ instrBound e :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encInstrs_tree_bound t e

theorem encExpr_tree_bound (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ bs, encExpr (e.code t) = .ok bs ∧
      bs.length ≤ instrBound e + 1 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncode.encExpr_tree_bound t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
