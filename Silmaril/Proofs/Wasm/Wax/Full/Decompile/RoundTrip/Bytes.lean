module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.ModuleThms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

/- The byte entry proof starts from the production decoder result.  It does not
   redefine the decoder or use the byte-lifting API. -/
theorem singleI32Const_decompileBytes_of_decode {b : ByteArray}
    (hd : Binary.Core.Decode.decodeModule b = .ok singleI32Const) :
    Convert.decompileBytes b = .ok singleI32Const_decompiled := by
  obtain ⟨v, hv, hvm⟩ := Input.ofBytes_complete hd singleI32Const_valid
  unfold Convert.decompileBytes
  simp only [hv]
  rw [hvm, singleI32Const_decompile]

theorem singleI32Const_withinLocalsLimit :
    Binary.Core.WithinLocalsLimit singleI32Const := by
  intro f hf
  have hf' : f = (Wasm.Func.mk ⟨⟨0, by decide⟩⟩ []
      [.intConst .i32 (BitVec.ofNat 32 7)]) := by
    simpa [singleI32Const] using hf
  subst f
  decide

theorem singleI32Const_decompileBytes_of_encodes {b : ByteArray}
    (he : Binary.Core.Encodes b.data.toList singleI32Const) :
    Convert.decompileBytes b = .ok singleI32Const_decompiled := by
  apply singleI32Const_decompileBytes_of_decode
  have hd : Binary.Core.decode? b = some singleI32Const :=
    Binary.Core.decode?_eq_some_iff'.mpr ⟨he, singleI32Const_withinLocalsLimit⟩
  cases hdec : Binary.Core.Decode.decodeModule b with
  | error e =>
      simp [Binary.Core.decode?, hdec] at hd
  | ok m =>
      simp [Binary.Core.decode?, hdec] at hd
      subst m
      exact hdec

theorem singleI32Const_decompileBytes_of_encoded {bs : List UInt8}
    (henc : Binaryen.Exe.encodeModule? singleI32Const = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok singleI32Const_decompiled := by
  apply singleI32Const_decompileBytes_of_encodes
  rw [toArray_data]
  exact Binaryen.Exe.encodeModule?_sound henc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.RoundTrip
