module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeExportSection

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The fixed export section of `treeMod` has the canonical `run` export
and its production section encoding. -/
theorem encExportSection_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    encVec encExport (treeMod t (e.code t)).exports =
        .ok (encU 1 ++ [3, 114, 117, 110, 0, 0]) ∧
      encSection 7 1 (encU 1 ++ [3, 114, 117, 110, 0, 0]) =
        .ok ([7] ++ encU (encU 1 ++ [3, 114, 117, 110, 0, 0]).length ++
          (encU 1 ++ [3, 114, 117, 110, 0, 0])) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeExportSection.encExportSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
