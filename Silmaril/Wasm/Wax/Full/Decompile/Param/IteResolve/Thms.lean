module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteResolve

@[expose] public section

/-! # Resolve and Core projection of the `if` model (R)

This is stage R of the production Wasm byte round trip for the all-`i32` single-`if` model
(`IteTopModel`). It covers the stage after lowering in production `Pipeline.toOutput`. The
statements hold for **every** triple of trees `c`, `a`, `b`, rotations included, and carry **no
premise**. Neither lowering, the validator nor the writer is involved.

* `resolve_itLowered`: production resolution `Resolve.module_ o (itLowered c a b)` returns
  exactly the explicit output `itOutput c a b` (`IteResolve.Defs`), for **any** resolver options
  `o`. `resolve_itLowered_pipeline` is the instance at the pipeline's
  `Pipeline.resolveOptions {}`. The output has:
  * the payload `itPayload c a b`: one function type `(i32, i32) → i32`, one function, the
    export `"run"`, and the body `itBcode c a b` with no declared locals;
  * the metadata `itMetadata`: names `f_0`, `t_0`, `x_0`, `x_1`, and no labels, features or code
    metadata;
  * the default encoding.
* `toCoreModule_itPayload`: the Bridge projects that payload to exactly `iMod c a b`, with the
  plain layout (`{}`: no tables).
* `resolveToCore_itLowered`: the two composed (`resolveToCore`, the post-lowering part of
  `RoundTrip.compileCore`).

These statements are structural, about production's resolve and Bridge stages. They are not
semantic, and they say nothing about bytes: Wax's validator (V) and writer (W) consume
`itOutput c a b` and are separate. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **Production resolution** of the lowered `if` model: exactly `itOutput c a b`, under any
resolver options. -/
theorem resolve_itLowered (o : Resolve.Options) (c a b : BTree) :
    Resolve.module_ o (itLowered c a b) = .ok (itOutput c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteResolveP.resolve_itLowered o c a b

/-- The same at the options production `Pipeline.toOutput` uses. -/
theorem resolve_itLowered_pipeline (po : Options) (c a b : BTree) :
    Resolve.module_ (Pipeline.resolveOptions po) (itLowered c a b) = .ok (itOutput c a b) :=
  resolve_itLowered _ c a b

/-- **Core projection** of the resolved payload: exactly `iMod c a b`, with the plain layout. -/
theorem toCoreModule_itPayload (c a b : BTree) :
    Bridge.toCoreModule (itPayload c a b) = .ok (iMod c a b, {}) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteResolveP.toCoreModule_itPayload c a b

/-- Resolution then Core projection of the lowered `if` model. -/
theorem resolveToCore_itLowered (c a b : BTree) :
    resolveToCore (itLowered c a b) = .ok (iMod c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteResolveP.resolveToCore_itLowered c a b

end Silmaril.Wasm.Wax.Full.Decompile.Param
