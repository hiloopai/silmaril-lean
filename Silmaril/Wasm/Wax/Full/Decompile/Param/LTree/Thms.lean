module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LTree.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLTree

@[expose] public section

/-! # Operator trees over any local: agreement with `XTree` and `OpTree`

* `LTree.code_toX`: the `XTree` embedding has the same Core code.
* `OpTree.wax_toL`, `OpTree.tcode_toL`, `OpTree.toX_toL`: a parameter-only tree keeps its Wax
  expression, lowered text code and `XTree` form under `OpTree.toL`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem LTree.code_toX {n : Nat} (t : Silmaril.Wasm.IntType) (c : LTree n) :
    (c.toX t).code = c.code t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP.code_toX t c

theorem OpTree.wax_toL (nl : Nat) (e : OpTree) : (e.toL nl).wax = e.wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP.wax_toL nl e

theorem OpTree.tcode_toL (nl : Nat) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (e.toL nl).tcode t = e.tcode t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP.tcode_toL nl t e

theorem OpTree.toX_toL (nl : Nat) (t : Silmaril.Wasm.IntType) (e : OpTree) :
    (e.toL nl).toX t = e.toX t :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LTreeP.toX_toL nl t e

end Silmaril.Wasm.Wax.Full.Decompile.Param
