module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeTypeSection

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binaryen.Exe

/-- The fixed type section of `treeMod` has a concrete production encoding.
This checkpoint covers only the type vector and section wrapper. -/
theorem encTypeSection_tree_eq (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ∃ body, encVec encRecType (treeMod t (e.code t)).types = .ok body ∧
      encSection 1 1 body = .ok ([1] ++ encU body.length ++ body) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeTypeSection.encTypeSection_tree_eq t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
