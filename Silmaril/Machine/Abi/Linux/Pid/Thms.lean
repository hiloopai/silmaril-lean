module

import Std.Tactic.BVDecide
public import Silmaril.Machine.Abi.Linux.Pid.Defs

@[expose] public section
namespace Silmaril.Machine.Abi.Linux.Pid
open Silmaril.Machine.Abi.Linux.Prot (CInt)

theorem native_cInt_roundtrip (value : CInt) :
    cIntFromNative (nativeFromCInt value) = value := by
  cases value with
  | mk raw =>
    apply congrArg (fun bits => CInt.mk bits)
    simp [nativeFromCInt]

example : decodeKill (CInt.mk (BitVec.ofNat 32 0)) = .ok .callerGroup := by
  simp [decodeKill, selectorShape, CInt.unsigned, BitVec.toNat_ofNat]
example : decodeWaitPidResult (CInt.mk (BitVec.ofNat 32 0)) = .noStatusWnohang := by
  simp [decodeWaitPidResult, CInt.unsigned, BitVec.toNat_ofNat]

end Silmaril.Machine.Abi.Linux.Pid
