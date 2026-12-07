module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DLowerAt.Thms

@[expose] public section

/-! # Proofs: the declared-local exact-bytes fixpoint

The same composition as `PwBytesFixpoint.fixpoint_of`: `dMod_bytes_renderParse` for the bytes and
the source prefix, and `pipeline_d` (from `lowerD_of`) for `compileCore`. `sourcePrefix` is
deterministic, so the pipeline's parse result is the byte chain's `p`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DBytesFixpoint

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem fixpoint (f : DFn) (hwr : ∀ w ∈ f.ws, w.2.NoRot)
    (hwd : ∀ w ∈ f.ws, w.2.depth ≤ 99997)
    (hnl : f.nl ≤ Binary.Core.Decode.maxLocals) (hbound : dBound f + 14 < 2 ^ 32) :
    ∃ bs str p, Binaryen.Exe.encodeModule? (dMod f) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", f.toX)]) ∧
      Render.render (xtreesAstL [("run", f.toX)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (dMod f) ∧
      Binaryen.Exe.encodeModule? (dMod f) = .ok bs := by
  obtain ⟨bs, str, p, henc, hdec, hr, hp, -⟩ := dMod_bytes_renderParse f hnl hbound
  have hpipe := pipeline_d f hwr hwd
  have hsp : RoundTrip.sourcePrefix (dMod f) = .ok p := by
    simp [RoundTrip.sourcePrefix, decompile_d, hr, hp, Except.mapError, bind, Except.bind]
  have hc : RoundTrip.compileCore p = .ok (dMod f) := by
    simpa [RoundTrip.pipeline, hsp, bind, Except.bind] using hpipe
  exact ⟨bs, str, p, henc, hdec, hr, hp, hc, henc⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DBytesFixpoint
