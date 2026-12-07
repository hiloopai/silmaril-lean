module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstLocated.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

/-! # Proofs: from bytes to the located source of the immutable `i32` global-read module -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The production parse of the rendered text is the located template. -/
theorem parse_located (b : BitVec 32) :
    ∃ ls gl, parseString (gConstText b) = .ok (gConstAstAt b ls gl) := by
  obtain ⟨ls, gl, h⟩ := sourcePrefix_gConstI32_located b
  refine ⟨ls, gl, ?_⟩
  simp only [RoundTrip.sourcePrefix, decompile_gConstI32, render_gConstAst, Except.mapError,
    bind, Except.bind] at h
  cases hp : parseString (gConstText b) with
  | error e => rw [hp] at h; cases h
  | ok p => rw [hp] at h; cases h; rfl

/-- Production decode of the encoder's bytes is the module. -/
theorem decode_encoded (b : BitVec 32) {bs : List UInt8}
    (he : Binaryen.Exe.encodeModule? (gConstI32 b) = .ok bs) :
    Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok (gConstI32 b) := by
  have hd := Binary.Core.decode?_encodeModule? he (gConstI32_withinLocalsLimit b)
  unfold Binary.Core.decode? at hd
  split at hd <;> simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstBytesSource
