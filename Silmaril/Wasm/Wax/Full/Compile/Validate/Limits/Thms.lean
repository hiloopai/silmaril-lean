module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.Limits

public section

/-! # Memory and table limits: the checkers decide the judgements -/

namespace Silmaril.Wasm.Wax.Full.Validate

open Target

theorem checkBounds_ok_iff {b : Nat} {l : Limits} :
    checkBounds b l = .ok () ↔ BoundedBy b l :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkBounds_ok_iff

theorem checkMemLimits_ok_iff {l : Limits} : checkMemLimits l = .ok () ↔ MemLimitsOk l :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkMemLimits_ok_iff

theorem checkTableLimits_ok_iff {l : Limits} :
    checkTableLimits l = .ok () ↔ TableLimitsOk l :=
  Proofs.Wasm.Wax.Full.Compile.Validate.checkTableLimits_ok_iff

/-- With the default page size, a 32-bit memory has at most 65536 pages. -/
theorem maxMemoryPages_i32_default : maxMemoryPages .i32 16 = 65536 := by decide

/-- With the default page size, a 64-bit memory has at most 2^48 pages. -/
theorem maxMemoryPages_i64_default : maxMemoryPages .i64 16 = 2 ^ 48 := by decide

/-- With one-byte pages, a 32-bit memory has at most `2^32 - 1` pages: the page index
bound, not the byte span, is the binding one. -/
theorem maxMemoryPages_i32_byte : maxMemoryPages .i32 0 = 2 ^ 32 - 1 := by decide

end Silmaril.Wasm.Wax.Full.Validate
