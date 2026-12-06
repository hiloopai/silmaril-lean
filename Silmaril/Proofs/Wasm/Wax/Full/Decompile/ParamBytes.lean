module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm
open Silmaril.Wasm.Binary.Core
open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem decompileBytes_constI32_of_decode {b : BitVec 32} {bytes : ByteArray}
    (hv : Validation.ModuleValid (constI32 b))
    (hd : Binary.Core.Decode.decodeModule bytes = .ok (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) := by
  obtain ⟨v, hinput, hvm⟩ := Input.ofBytes_complete hd hv
  unfold Convert.decompileBytes
  simp only [hinput]
  rw [hvm, decompile_constI32]

theorem decompileBytes_constI32_of_encodes {b : BitVec 32} {bytes : ByteArray}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Binary.Core.WithinLocalsLimit (constI32 b))
    (he : Binary.Core.Encodes bytes.data.toList (constI32 b)) :
    Convert.decompileBytes bytes = .ok (constAst b) := by
  apply decompileBytes_constI32_of_decode hv
  have hd : Binary.Core.decode? bytes = some (constI32 b) :=
    Binary.Core.decode?_eq_some_iff'.mpr ⟨he, hmax⟩
  cases hdec : Binary.Core.Decode.decodeModule bytes with
  | error e =>
      simp [Binary.Core.decode?, hdec] at hd
  | ok m =>
      simp [Binary.Core.decode?, hdec] at hd
      subst m
      rfl

theorem decompileBytes_constI32_of_encoded {b : BitVec 32} {bs : List UInt8}
    (hv : Validation.ModuleValid (constI32 b))
    (hmax : Binary.Core.WithinLocalsLimit (constI32 b))
    (henc : Binaryen.Exe.encodeModule? (constI32 b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (constAst b) := by
  apply decompileBytes_constI32_of_encodes hv hmax
  rw [toArray_data]
  exact Binaryen.Exe.encodeModule?_sound henc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param
