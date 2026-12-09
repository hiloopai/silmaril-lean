module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BytesSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwResolve.Thms

@[expose] public section

/-! # Proofs: the parameter-write exact-bytes fixpoint, given the lowering premise -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem fixpoint_of (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree)
    (hL : Task.lowerPw t ws e) (hbound : pwBound ws e + 8 < 2 ^ 32) :
    ∃ bs str p, Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) ∧
      Render.render (xtreesAstL [("run", pwFn t ws e)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod t ws e) ∧
      Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs := by
  obtain ⟨bs, str, p, henc, hdec, hr, hp, -⟩ := pwMod_bytes_renderParse t ws e hbound
  have hpipe := pipeline_pw_of t ws e hL
  have hsp : RoundTrip.sourcePrefix (pwMod t ws e) = .ok p := by
    simp [RoundTrip.sourcePrefix, decompile_pw, hr, hp, Except.mapError, bind, Except.bind]
  have hc : RoundTrip.compileCore p = .ok (pwMod t ws e) := by
    simpa [RoundTrip.pipeline, hsp, bind, Except.bind] using hpipe
  exact ⟨bs, str, p, henc, hdec, hr, hp, hc, henc⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint
