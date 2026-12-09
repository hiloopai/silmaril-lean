module

public import Silmaril.Machine.ArchFragment.X86.Defs
public import Silmaril.Numeric.Ieee754.Std.ProfileBridge
import Silmaril.Proofs.Machine.ArchFragment.X86

/-!
# The x86 architecture fragment agrees with the existing x86 models

Each framed step on the whole state `Features.State` (`arch.sem`), and, where the model has
one, its agreement with the existing semantics, with RIP advanced and memory untouched by
`retire`:

| Instruction | Whole state | Existing semantics |
| --- | --- | --- |
| `ADD` | `add_sem`: `X86.Instr.exec (.alu .add d s)` on the core | (the same) |
| `ADDSS` | `addss_sem`: `writeXmmLegacy` and MXCSR, or `#XM` | `addss_exec`: `Features.floatExt.exec` |
| `VPXOR` (VEX.256) | `vpxor256_sem`: `writeYmmVex` | `vpxor256_exec`: `Features.Avx.exec` |
| `VPXORD` (EVEX.512, unmasked) | `vpxordZ_sem`: `writeZmm` | none; `vpxordZ_lane` is the SDM's per-element form |
| `FCHS` | `fchs_sem`: `setX87` of `fchsX87`, or `#MF` | `fchs_exec`: `Features.Fpu.exec` |

Further facts:

* `writeKey_gpr`, `writeKey_zmm`, …: writing one key of the schema is the existing state update.
* `xmmAlias_regs`, `ymmAlias_regs`: the aliases XMMi and YMMi (`RegisterLayout.view`s of the
  schema cell `zmm i`) read `Features.State.xmm` and `ymm`; `writeXmmLegacy_eq`: a legacy-SSE
  write is a put through the XMM lens of that cell.
* `vpxor256_zmm_high`, `addss_upper128`: the aliasing is on one storage slot. A VEX.256 write
  zeroes bits 511:256 of the ZMM key; a legacy-SSE ADDSS keeps bits 511:128.
* `footprint_vpxordZ_k`: unmasked VPXORD reads no opmask register.
* `fchsX87_regs`: FCHS changes at most the physical register that is ST(0) under the current
  TOP.
* `addss_value_std`: with DAZ clear and FZ inactive, the binary32 value ADDSS writes has, for
  finite operands and a result in range, the value of `Std`'s x86 addition
  (`Std.ProfileBridge.add32` at `Isa.x86SSE`). No such claim is made for x87.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86

open Silmaril.X86 (Reg Word Flags XReg AluOp)
open Silmaril.X86.Features (State VReg X87 Fault Result floatExt)
open Silmaril.X86.Features.Avx (vreg)
open Silmaril.X86.Float (MXCSR lane setLane signal)
open Silmaril.Process (Memory)

/-! ## Writing one key -/

theorem writeKey_gpr (s : State) (r : Reg) (v : Word) :
    writeKey fields s (.gpr r) v = { s with core := s.core.write r v } :=
  Proofs.Machine.ArchFragment.X86.writeKey_gpr s r v

theorem writeKey_flags (s : State) (f : Flags) :
    writeKey fields s .flags f = { s with core := { s.core with flags := f } } := rfl

theorem writeKey_zmm (s : State) (i : VReg) (v : BitVec 512) :
    writeKey fields s (.zmm i) v = s.writeZmm i v :=
  Proofs.Machine.ArchFragment.X86.writeKey_zmm s i v

theorem writeKey_mxcsr (s : State) (m : MXCSR) : writeKey fields s .mxcsr m = s.setMxcsr m := rfl

theorem writeKey_x87 (s : State) (x : X87) : writeKey fields s .x87 x = s.setX87 x := rfl

/-! ## Aliases -/

/-- XMMi, as a view of the schema cell `zmm i`, is `Features.State.xmm`. -/
theorem xmmAlias_regs (s : State) (i : VReg) : (xmmAlias i).get (arch.regs.get s) = s.xmm i := by
  show xmmLow.get (schema.fileEquiv (schema.fileEquiv.symm (fields.get s)) (.zmm i)) = _
  rw [Equiv.apply_symm_apply]; rfl

/-- YMMi, as a view of the schema cell `zmm i`, is `Features.State.ymm`. -/
theorem ymmAlias_regs (s : State) (i : VReg) : (ymmAlias i).get (arch.regs.get s) = s.ymm i := by
  show ymmLow.get (schema.fileEquiv (schema.fileEquiv.symm (fields.get s)) (.zmm i)) = _
  rw [Equiv.apply_symm_apply]; rfl

/-- A legacy-SSE write of XMMi is a put through the XMM lens of the cell `zmm i`. -/
theorem writeXmmLegacy_eq (s : State) (i : VReg) (v : BitVec 128) :
    s.writeXmmLegacy i v = writeKey fields s (.zmm i) (xmmLow.put (s.zmm i) v) :=
  (writeKey_zmm s i _).symm

/-! ## Integer -/

theorem add_sem (d r : Reg) (s : State) :
    arch.sem (.add d r) s =
      .ok { s with core := (Silmaril.X86.Instr.alu .add d r).exec s.core } :=
  Proofs.Machine.ArchFragment.X86.add_sem d r s

/-! ## Scalar SSE -/

theorem addss_sem (d r : XReg) (s : State) :
    arch.sem (.addss d r) s =
      let x := lane .single (s.xmm d.toV)
      let y := lane .single (s.xmm r.toV)
      match signal s.mxcsr (Silmaril.X86.Float.Scalar.binaryDetected s.mxcsr .single .add x y) with
      | .error m => .error (.simdException m)
      | .ok m => .ok ((s.writeXmmLegacy d.toV (setLane .single (s.xmm d.toV)
          (Silmaril.X86.Float.Scalar.binary s.mxcsr .single .add x y).value)).setMxcsr m) :=
  Proofs.Machine.ArchFragment.X86.addss_sem d r s

/-- The step is the existing scalar-SSE lane on the extended state, retired. -/
theorem addss_exec (d r : XReg) (n : Nat) (s : State) (mem : Memory) :
    floatExt.exec (.arith .add .single d (.reg r)) n s mem =
      retire (Silmaril.X86.Float.encode (.arith .add .single d (.reg r))).length mem
        (arch.sem (.addss d r) s) :=
  Proofs.Machine.ArchFragment.X86.addss_exec d r n s mem

/-- A legacy-SSE write keeps bits 511:128 of the destination's ZMM key. -/
theorem addss_upper128 {d r : XReg} {s t : State} (h : arch.sem (.addss d r) s = .ok t) :
    t.upper128 d.toV = s.upper128 d.toV :=
  Proofs.Machine.ArchFragment.X86.addss_upper128 h

section Bridge

open Float.Model Float.Model.UnpackedFloat
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std Silmaril.Numeric.Float
open Silmaril.Numeric.Ieee754.Conformance Silmaril.Numeric.Ieee754.Std.CoreBridge
open Silmaril.Numeric.Ieee754.Std.ProfileBridge (f32)

/-- The value ADDSS computes (`Float.Scalar.binary`, the lane `addss_sem` writes) is, with DAZ
clear and FZ inactive, for finite operands and a result in range, the value of `Std`'s x86
binary32 addition in MXCSR's rounding direction. -/
theorem addss_value_std (m : MXCSR) (hdaz : m.daz = false) (hfz : (m.fz && m.um) = false)
    (x y : BitVec 32) {a b : ℚ} (hx : (f32 x).toRat? = some a) (hy : (f32 y).toRat? = some b)
    (inRange : NoExponentOverflow .binary32 (Rounding.roundUnpacked .binary32 m.rounding
      (Rounding.addExact m.rounding (f32 x).model.unpack (f32 y).model.unpack))) :
    (f32 (Silmaril.X86.Float.Scalar.binary m .single .add x y).value).toRat? =
      datumValue? (Interchange.binary32.decode
        (Isa.x86SSE.add Interchange.binary32.encoding m.rounding (f32 x).toStd (f32 y).toStd).1) :=
  ProfileBridge.add32 m.profile hdaz hfz Isa.x86SSE m.rounding x y hx hy inRange

end Bridge

/-! ## AVX (VEX.256) -/

theorem vpxor256_sem (d a b : BitVec 4) (s : State) :
    arch.sem (.vpxor256 d a b) s =
      .ok (s.writeYmmVex (vreg d) (s.ymm (vreg a) ^^^ s.ymm (vreg b))) :=
  Proofs.Machine.ArchFragment.X86.vpxor256_sem d a b s

/-- On every VEX.256 register form of `VPXOR`, the AVX lane's `exec` is the step, retired. -/
theorem vpxor256_exec (i : Silmaril.X86.Features.Avx.Syntax) (hop : i.1.op = .pxor)
    (hl : i.1.l = true) {b : BitVec 4} (hrm : i.1.rm = .reg b) (len : Nat) (s : State)
    (mem : Memory) :
    Silmaril.X86.Features.Avx.exec i len s mem =
      retire len mem (arch.sem (.vpxor256 i.1.reg i.1.vvvv b) s) :=
  Proofs.Machine.ArchFragment.X86.vpxor256_exec i hop hl hrm len s mem

/-- A VEX.256 write zeroes bits 511:256 of the destination's ZMM key. -/
theorem vpxor256_zmm_high (d a b : BitVec 4) (s : State) :
    (fun t => (t.zmm (vreg d)).extractLsb' 256 256) <$> arch.sem (.vpxor256 d a b) s = .ok 0 := by
  rw [vpxor256_sem]
  exact congrArg Except.ok (State.zmm_high_writeYmmVex_same _ _ _)

/-! ## AVX-512 (EVEX.512, unmasked) -/

theorem vpxordZ_sem (d a b : VReg) (s : State) :
    arch.sem (.vpxordZ d a b) s = .ok (s.writeZmm d (s.zmm a ^^^ s.zmm b)) :=
  Proofs.Machine.ArchFragment.X86.vpxordZ_sem d a b s

/-- The SDM's operation, element by element: each doubleword of the result is the XOR of the
corresponding doublewords. -/
theorem vpxordZ_lane (x y : BitVec 512) (j : Nat) :
    Silmaril.X86.Features.Avx.lane 32 j (x ^^^ y) =
      Silmaril.X86.Features.Avx.lane 32 j x ^^^ Silmaril.X86.Features.Avx.lane 32 j y :=
  Proofs.Machine.ArchFragment.X86.xor_lane x y j

/-- Unmasked VPXORD reads no opmask register. -/
theorem footprint_vpxordZ_k (d a b : VReg) (j : Silmaril.X86.Features.KReg) :
    footprint (.vpxordZ d a b) (.k j) = false := by
  simp [footprint]

/-! ## x87 -/

theorem fchs_sem (s : State) : arch.sem .fchs s = (fun x => s.setX87 x) <$> fchsX87 s.x87 :=
  Proofs.Machine.ArchFragment.X86.fchs_sem s

/-- The step is the x87 lane's `exec`, retired; in particular FCHS is never `unmodeled`. -/
theorem fchs_exec (len : Nat) (s : State) (mem : Memory) :
    Silmaril.X86.Features.Fpu.exec (.nullary .fchs) len s mem = retire len mem (arch.sem .fchs s) :=
  Proofs.Machine.ArchFragment.X86.fchs_exec len s mem

/-- FCHS changes at most the physical register that is ST(0) under the current TOP. -/
theorem fchsX87_regs {x y : X87} (h : fchsX87 x = .ok y) {p : Fin 8} (hp : p ≠ x.phys 0) :
    y.regs p = x.regs p :=
  Proofs.Machine.ArchFragment.X86.fchsX87_regs h hp

end Silmaril.Machine.ArchFragment.X86
