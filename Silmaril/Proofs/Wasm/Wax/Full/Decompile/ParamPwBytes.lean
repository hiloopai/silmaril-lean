module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeSource.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Input.Thms
public import Silmaril.Wasm.Binary.Core.Canonical.Thms

@[expose] public section

/-! # Proofs: byte entry for the parameter-write subprofile

The reader side is generic. The certified encoder's output decodes back to the module
(`decode?_encodeModule?`), and the input stage accepts it (`Input.ofBytes_complete`). Validity
comes from production `decompile` succeeding (`valid_of_decompile`). So any module that
decompiles, is within the locals limit, and is encoded, decompiles from its bytes. The
subprofile then needs only #8875's `decompile_pw` and the absence of declared locals. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem valid_of_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    (h : Convert.decompile m = .ok d) : Validation.ModuleValid m := by
  cases hi : Input.ofModule m with
  | ok v => exact Input.ofModule_ok_iff.mp ⟨v, hi⟩
  | error e =>
    unfold Convert.decompile at h
    simp only [hi] at h
    cases h

theorem decompileBytes_of_encoded_decompile {m : Silmaril.Wasm.Module} {d : Module Loc}
    {bs : List UInt8} (hdec : Convert.decompile m = .ok d)
    (hmax : Binary.Core.WithinLocalsLimit m) (henc : Binaryen.Exe.encodeModule? m = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok d := by
  have hd : Binary.Core.decode? ⟨bs.toArray⟩ = some m :=
    Binary.Core.decode?_encodeModule? henc hmax
  have hd' : Binary.Core.Decode.decodeModule ⟨bs.toArray⟩ = .ok m := by
    unfold Binary.Core.decode? at hd
    split at hd <;> simp_all
  obtain ⟨v, hin, hvm⟩ := Input.ofBytes_complete hd' (valid_of_decompile hdec)
  unfold Convert.decompileBytes
  simp only [hin]
  rw [hvm, hdec]

theorem pwMod_withinLocalsLimit (t : IntType) (ws : List (Fin 2 × OpTree)) (e : OpTree) :
    Binary.Core.WithinLocalsLimit (pwMod t ws e) := by
  intro f hf
  simp [pwMod, xtreesModL, bfnMod, pwFn, XFnL.toB] at hf
  obtain ⟨rfl⟩ := hf
  simp

theorem decompileBytes_pwMod_of_encoded {t : IntType} {ws : List (Fin 2 × OpTree)} {e : OpTree}
    {bs : List UInt8} (henc : Binaryen.Exe.encodeModule? (pwMod t ws e) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", pwFn t ws e)]) :=
  decompileBytes_of_encoded_decompile (decompile_pw t ws e) (pwMod_withinLocalsLimit t ws e) henc

/-- The representative's encoder output. -/
def pwRepBytes : List UInt8 :=
  [0, 97, 115, 109, 1, 0, 0, 0, 1, 7, 1, 96, 2, 127, 127, 1, 127, 3, 2, 1, 0, 7, 7, 1, 3, 114,
   117, 110, 0, 0, 10, 13, 1, 11, 0, 32, 0, 32, 1, 106, 33, 0, 32, 0, 11]

theorem pwRep_encodeModule_toOption :
    (Binaryen.Exe.encodeModule? (pwMod .i32 pwRepWrites pwRepValue)).toOption = some pwRepBytes := by
  decide +kernel

theorem pwRep_encodeModule :
    Binaryen.Exe.encodeModule? (pwMod .i32 pwRepWrites pwRepValue) = .ok pwRepBytes := by
  have h := pwRep_encodeModule_toOption
  cases he : Binaryen.Exe.encodeModule? (pwMod .i32 pwRepWrites pwRepValue) with
  | error e => rw [he] at h; cases h
  | ok bs => rw [he] at h; cases h; rfl

theorem pwRep_decompileBytes :
    Convert.decompileBytes ⟨pwRepBytes.toArray⟩ =
      .ok (xtreesAstL [("run", pwFn .i32 pwRepWrites pwRepValue)]) :=
  decompileBytes_pwMod_of_encoded pwRep_encodeModule

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.PwBytes
