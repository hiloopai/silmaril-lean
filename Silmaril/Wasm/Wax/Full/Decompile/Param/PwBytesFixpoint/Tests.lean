module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpoint.Thms

/-! # The representative `x_0 = x_0 + x_1; x_0;`

* **Proof:** the fixpoint theorem at the representative, given its lowering premise. The
  encoder bytes are the kernel-checked `pwRepBytes` (`pwRep_encodeModule`).
* **Executable check, not a proof:** `#guard` runs the compiled production chain on
  `pwRepBytes`: decompile, render, parse, `compileCore`, re-encode. It gets `pwRepBytes`
  back. The kernel cannot reduce the whole chain, so this is a run check only. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpointTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The fixpoint at the representative, with its exact encoder bytes, given `Task.lowerPw`. -/
theorem pwRep_bytes_fixpoint_of (hL : Task.lowerPw .i32 pwRepWrites pwRepValue) :
    ∃ str p, Convert.decompileBytes ⟨pwRepBytes.toArray⟩ =
        .ok (xtreesAstL [("run", pwFn .i32 pwRepWrites pwRepValue)]) ∧
      Render.render (xtreesAstL [("run", pwFn .i32 pwRepWrites pwRepValue)]) = .ok str ∧
      parseString str = .ok p ∧
      RoundTrip.compileCore p = .ok (pwMod .i32 pwRepWrites pwRepValue) ∧
      Silmaril.Wasm.Binaryen.Exe.encodeModule? (pwMod .i32 pwRepWrites pwRepValue) =
        .ok pwRepBytes := by
  obtain ⟨bs, str, p, he, hd, hr, hp, hc, -⟩ :=
    pwMod_bytes_fixpoint_of .i32 pwRepWrites pwRepValue hL (by decide)
  rw [pwRep_encodeModule] at he
  cases he
  exact ⟨str, p, hd, hr, hp, hc, pwRep_encodeModule⟩

/-- The compiled production chain on `pwRepBytes`. -/
meta def repChain : Option (List UInt8) :=
  match Convert.decompileBytes ⟨pwRepBytes.toArray⟩ with
  | .error _ => none
  | .ok d => match Render.render d with
    | .error _ => none
    | .ok s => match parseString s with
      | .error _ => none
      | .ok p => match RoundTrip.compileCore p with
        | .error _ => none
        | .ok m => (Silmaril.Wasm.Binaryen.Exe.encodeModule? m).toOption

#guard repChain == some pwRepBytes

end Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytesFixpointTests
