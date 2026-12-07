module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes

@[expose] public section

/-! # `LFn`: the exact-bytes fixpoint

For every `lMod f` within the bounds below, the production chain from the encoder's bytes back to
the encoder's bytes closes:
1. the production encoder writes `bs` (`encodeModule?`);
2. production `Convert.decompileBytes` reads `bs` to the decompiled AST;
3. production `Render.render` renders it as `str`;
4. production `parseString` parses `str` to `p`;
5. production `RoundTrip.compileCore` (lower, resolve, Core projection) returns `lMod f`;
6. re-encoding gives the **same** bytes `bs`.

Steps 1–2 use the existing `XTrees` seam `xtreesModL_encode_decompileBytes`. Its premises are
discharged from `LFn` where `LFn` decides them:
* typing: `xtypesOk_l`, since every local is `int t` and an `LTree` types to `int t`;
* the locals count: `LFn.bounded`;
* the type and export bounds: constants.

Steps 3–4 are the source lane's `sourcePrefix_l` (#9423). Step 5 is `pipeline_l` (#9424).

**Bounds, all explicit:**
* every write tree is rotation-free with `depth ≤ 99997`, and the result tree is rotation-free
  with `depth ≤ 99999` (lowering);
* the code-section bound `xModCodeBound [("run", f.toX)] < 2 ^ 32` (encoder);
* `f.nl ≤ Decode.maxLocals` (decoder). Beyond it the production decoder rejects the encoder's
  bytes, as for `DFn` (`DLimit`).

**Scope.** These are encoder-produced bytes only; arbitrary input bytes are not covered. The round
trip is structural, through production's own stages. There is no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- Every `LFn` is well typed for the `XTrees` encoder seam. -/
theorem xtypesOk_l (f : LFn) : xtypesOkL [("run", f.toX)] = true :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes.xtypesOk_l f

/-- **Encoder bytes to `decompileBytes`**, within the code bound and the locals limit. -/
theorem lMod_encode_decompileBytes (f : LFn) (hcode : xModCodeBound [("run", f.toX)] < 2 ^ 32)
    (hnl : f.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (lMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes.encode_decompileBytes_l f hcode hnl

/-- **The `LFn` exact-bytes fixpoint**, within the fuel, encoder and decoder bounds. -/
theorem lMod_bytes_fixpoint (f : LFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997) (her : f.e.NoRot) (hed : f.e.depth ≤ 99999)
    (hcode : xModCodeBound [("run", f.toX)] < 2 ^ 32)
    (hnl : f.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (lMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (lMod f) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (lMod f) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.ParamLFnBytes.fixpoint f hwr hwd her hed hcode hnl

end Silmaril.Wasm.Wax.Full.Decompile.Param
