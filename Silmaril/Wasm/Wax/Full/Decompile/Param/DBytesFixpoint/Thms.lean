module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamDBytesFixpoint

@[expose] public section

/-! # The declared-local exact-bytes fixpoint

For every `dMod f` within the bounds below, the production chain from the encoder's bytes back to
the encoder's bytes closes. The stages are explicit:
1. the production encoder writes `bs` (`encodeModule?`);
2. production `Convert.decompileBytes` reads `bs` to the decompiled AST
   `xtreesAstL [("run", f.toX)]`;
3. production `Render.render` renders it as text `str`;
4. production `parseString` parses `str` to `p`;
5. production `RoundTrip.compileCore` (lower, resolve, Core projection) returns `dMod f`;
6. re-encoding that module gives the **same** bytes `bs`.

This composes merged results only: `dMod_bytes_renderParse` (`BytesSource`) and `pipeline_d`
(`DLowerAt`, from `lowerD_of`).

**Bounds, all explicit:**
* every write's value is rotation-free with `depth ≤ 99997` (`lowerD_of`);
* `f.nl ≤ Decode.maxLocals`. Beyond it, the production decoder rejects the encoder's bytes
  (`DLimit.dMod_encoded_rejected`), so the fixpoint fails there;
* the encoder bound `dBound f + 14 < 2 ^ 32`;
* `DFn`'s own `2 + nl < 2 ^ 32`.

**Scope.** These are encoder-produced bytes only; arbitrary input bytes are not covered. The round
trip is structural, through production's own stages. There is no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The exact-bytes fixpoint for `dMod`**, within the fuel, locals and encoder bounds. -/
theorem dMod_bytes_fixpoint (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (hnl : f.nl ≤ Silmaril.Wasm.Binary.Core.Decode.maxLocals) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (dMod f) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (dMod f) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.DBytesFixpoint.fixpoint f hwr hwd hnl hbound

end Silmaril.Wasm.Wax.Full.Decompile.Param
