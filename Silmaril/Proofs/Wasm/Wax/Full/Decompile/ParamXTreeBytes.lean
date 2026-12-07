module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleLocals.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms

@[expose] public section

/-! # Proofs: XTrees modules from their encoder bytes -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeBytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

theorem withinLocalsLimit (fs : List (String × XFnL))
    (hlim : ∀ p ∈ fs, p.2.locals.length ≤ Binary.Core.Decode.maxLocals) :
    Binary.Core.WithinLocalsLimit (xtreesModL fs) := by
  intro f hf
  simp only [xtreesModL, bfnMod, List.mem_map] at hf
  obtain ⟨⟨⟨n, g⟩, i⟩, hmem, rfl⟩ := hf
  have hp : (n, g) ∈ List.map (fun p => (p.1, p.2.toB)) fs := List.fst_mem_of_mem_zipIdx hmem
  simp only [List.mem_map] at hp
  obtain ⟨p, hp, hpe⟩ := hp
  cases hpe
  simpa [XFnL.toB] using hlim p hp

theorem encode_decompileBytes (fs : List (String × XFnL))
    (hnd : (fs.map Prod.fst).Nodup) (hb : xlocalsBoundedL fs) (htys : xtypesOkL fs = true)
    (htype : xModTypeBound fs < 2 ^ 32) (hexport : xModExportBound fs < 2 ^ 32)
    (hcode : xModCodeBound fs < 2 ^ 32)
    (hlim : ∀ p ∈ fs, p.2.locals.length ≤ Binary.Core.Decode.maxLocals) :
    ∃ bs, Binaryen.Exe.encodeModule? (xtreesModL fs) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL fs) :=
  (xtreesModL_encodeModule_ok_of_bounds_xtypesOkL fs htys htype hexport hcode).imp fun _ he =>
    ⟨he, decompileBytes_of_encoded_decompile
      (decompile_xtreesModL fs (xModTypeBound_length_lt fs htype) hnd hb htys)
      (withinLocalsLimit fs hlim) he⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeBytes
