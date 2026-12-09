module

public import Silmaril.Machine.Abi.Linux.Pid.Thms
public import Silmaril.Process.LPS.Syscall

@[expose] public section
namespace Silmaril.Process.LPS

open Silmaril.Machine.Abi.Linux.Prot (CInt)
open Silmaril.Machine.Abi.Linux.Pid

/-- LPS's `pid32` view has the same low-32-bit value as the native ABI codec. -/
theorem cIntFromNative_pid32 (raw : Word) :
    cIntFromNative (pid32 raw) = cIntFromNative raw := by
  unfold cIntFromNative pid32 abiLow32 zw uns
  apply congrArg (fun bits => CInt.mk bits)
  apply BitVec.eq_of_toNat_eq
  simp
  have h : raw.toNat < 2 ^ 64 := raw.isLt
  omega

/-- Re-extending the codec's low-32-bit value is LPS's zero-extended `pid32` word. -/
theorem nativeFromCInt_cIntFromNative_pid32 (raw : Word) :
    nativeFromCInt (cIntFromNative raw) = pid32 raw := by
  unfold nativeFromCInt cIntFromNative pid32 abiLow32 zw uns
  apply BitVec.eq_of_toNat_eq
  simp
  have h : raw.toNat < 2 ^ 64 := raw.isLt
  omega

end Silmaril.Process.LPS
