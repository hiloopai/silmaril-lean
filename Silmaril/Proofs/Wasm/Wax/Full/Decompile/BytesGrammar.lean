module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.PwBytes.Thms

@[expose] public section

/-! # Proofs: `decompileBytes` on any bytes the decoder reads to a decompilable module -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.BytesGrammar

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

theorem of_decode {m : Silmaril.Wasm.Module} {d : Module Loc} {b : ByteArray}
    (hd : Binary.Core.Decode.decodeModule b = .ok m) (hdec : Convert.decompile m = .ok d) :
    Convert.decompileBytes b = .ok d := by
  obtain ⟨v, hin, hvm⟩ := Input.ofBytes_complete hd (Param.valid_of_decompile hdec)
  unfold Convert.decompileBytes
  simp only [hin]
  rw [hvm, hdec]

theorem of_encodes {m : Silmaril.Wasm.Module} {d : Module Loc} {b : ByteArray}
    (hdec : Convert.decompile m = .ok d) (hmax : Binary.Core.WithinLocalsLimit m)
    (he : Binary.Core.Encodes b.data.toList m) : Convert.decompileBytes b = .ok d := by
  have hd : Binary.Core.decode? b = some m := Binary.Core.decode?_complete he hmax
  apply of_decode _ hdec
  unfold Binary.Core.decode? at hd
  split at hd <;> simp_all

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.BytesGrammar
