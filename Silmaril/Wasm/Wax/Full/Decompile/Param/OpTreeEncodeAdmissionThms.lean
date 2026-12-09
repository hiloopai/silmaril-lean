module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
public import Silmaril.Wasm.Binary.Core.Modules
public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeEncodeAdmission

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Binaryen.Exe

/-- The production encoder admission predicate is true for every OpTree
module. This only normalizes the branch selecting the encoder body. -/
theorem treeMod_encode_admitted (t : Silmaril.Wasm.IntType) (e : OpTree) :
    ((true && !(treeMod t (e.code t)).data.isEmpty) ||
      (codesDataIdxs ((treeMod t (e.code t)).funcs.map fun f => (f.locals, f.body))).isEmpty) = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.OpTreeEncodeAdmission.treeMod_encode_admitted t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
