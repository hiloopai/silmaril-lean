module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

@[expose] public section

/-! # Proofs: over the decoder's locals limit, encoder bytes of `dMod f` are rejected -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DLimit

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem not_withinLocalsLimit (f : DFn) (h : Binary.Core.Decode.maxLocals < f.nl) :
    ¬ Binary.Core.WithinLocalsLimit (dMod f) := by
  intro hw
  have := hw (dFunc f) (by rw [dMod_funcs]; simp)
  simp [dFunc] at this
  omega

theorem encoded_rejected (f : DFn) (h : Binary.Core.Decode.maxLocals < f.nl) {bs : List UInt8}
    (he : Binaryen.Exe.encodeModule? (dMod f) = .ok bs) :
    Binary.Core.decode? ⟨bs.toArray⟩ = none ∧
      ∃ d, Convert.decompileBytes ⟨bs.toArray⟩ = .error (.input (.undecodable d)) := by
  have hs : Binary.Core.Encodes (ByteArray.mk bs.toArray).data.toList (dMod f) := by
    simpa using Binaryen.Exe.encodeModule?_sound he
  have hn := (Binary.Core.decode?_of_encodes hs).2.mpr (not_withinLocalsLimit f h)
  refine ⟨hn, ?_⟩
  cases hd : Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ with
  | ok m => simp [Binary.Core.decode?, hd] at hn
  | error d =>
    refine ⟨d, ?_⟩
    unfold Convert.decompileBytes
    rw [Input.ofBytes_undecodable_iff.mpr hd]
    rfl

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.DLimit
