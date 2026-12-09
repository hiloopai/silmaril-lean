module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BinOp.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBinOp

@[expose] public section

/-! # Production decompile of the binary operator profile, every type and operator -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Decompile equation**: for every integer type `t` and binary operator `o`, the production
decompiler returns `binOpAst t o`. -/
theorem decompile_binOpMod (t : Silmaril.Wasm.IntType) (o : Silmaril.Wasm.IntBinOp) :
    Convert.decompile (binOpMod t o) = .ok (binOpAst t o) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.decompile_binOp t o

end Silmaril.Wasm.Wax.Full.Decompile.Param
