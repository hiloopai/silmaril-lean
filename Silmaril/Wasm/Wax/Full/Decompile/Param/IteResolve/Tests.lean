module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Thms

/-! # Resolve and Core projection of the `if` model: representatives

The model `if x_0 + x_1 => i32 { do i32 { x_1; } } else { x_0.rotl(x_1) }` has a block in a
branch and a rotation in the other. With the pipeline's options, its lowered target resolves to
the explicit output, and the output projects to the Core module. Both hold with no premise. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolveTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Condition `x_0 + x_1`, then-branch `do i32 { x_1; }`, else-branch `x_0.rotl(x_1)`. -/
abbrev cR : BTree := .bin .add (.local 0) (.local 1)
abbrev aR : BTree := .blk (.local 1)
abbrev bR : BTree := .bin .rotl (.local 0) (.local 1)

example : Resolve.module_ (Pipeline.resolveOptions {}) (itLowered cR aR bR) =
    .ok (itOutput cR aR bR) :=
  resolve_itLowered_pipeline {} cR aR bR

example : Bridge.toCoreModule (itOutput cR aR bR).payload = .ok (iMod cR aR bR, {}) :=
  toCoreModule_itPayload cR aR bR

/-- The resolved body, spelled out: the condition, then the binary `if` around the branches. -/
example : itBcode cR aR bR =
    [.localGet 0, .localGet 1, .binOp (tnum .i32 .add),
     .if () (some (.valType .i32)) [.block () (some (.valType .i32)) [.localGet 1]]
       [.localGet 0, .localGet 1, .binOp (tnum .i32 .rotl)]] := rfl

example : resolveToCore (itLowered cR aR bR) = .ok (iMod cR aR bR) :=
  resolveToCore_itLowered cR aR bR

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolveTests
