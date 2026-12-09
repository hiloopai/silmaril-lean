module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeFuncSection

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/-- The fixed function section of `treeMod` has one type-index entry and a
concrete production section encoding. -/
theorem encFuncSection_tree_eq (t : IntType) (e : OpTree) :
    encVec (fun f : Func => pure (encIdx f.type)) (treeMod t (e.code t)).funcs =
        .ok (encU 1 ++ encU 0) ∧
      encSection 3 1 (encU 1 ++ encU 0) =
        .ok ([3] ++ encU (encU 1 ++ encU 0).length ++ (encU 1 ++ encU 0)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeFuncSection.encFuncSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
