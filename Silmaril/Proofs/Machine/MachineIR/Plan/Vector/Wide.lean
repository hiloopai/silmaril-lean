module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs

/-! Project extended-state retirement onto MachineIR's sixteen XMM registers.
In particular, writes must leave every *other* projected register unchanged. -/

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Vector
open Silmaril.Machine.MachineIR Silmaril.Machine.MachineIR.Plan.Vector
open Silmaril.X86 hiding State
open Silmaril.X86.Features hiding State Result

private theorem read_wide (s : State) (r : XReg) : s.wide.xmm r.toV = s.cpu.xmm r :=
  congrArg (fun cpu => cpu.xmm r) (Features.State.toFloat_withFloat _ s.cpu)

private theorem retireX (s : State) (n : Nat) (d : XReg) (v : BitVec 128) :
    ofPacked (.retired ((s.wide.writeXmmLegacy d.toV v).advance n) s.memory) =
      .ok ((Write.xmm d v).commit s n) := by
  have hx : (fun r : XReg => (s.wide.writeXmmLegacy d.toV v).xmm r.toV) =
      Machine.RegisterFile.write s.cpu.xmm d v := by
    funext r
    by_cases h : r = d
    · subst r
      simp
    · have hv : r.toV ≠ d.toV := fun eq => h (XReg.toV_injective eq)
      rw [Machine.RegisterFile.write_other _ _ _ _ h, ← read_wide]
      simp only [Features.State.xmm, Features.State.writeXmmLegacy_zmm_other _ _ hv]
  change Except.ok (State.mk ⟨{ s.cpu.core with rip := next s n },
    fun r => (s.wide.writeXmmLegacy d.toV v).xmm r.toV, s.cpu.mxcsr⟩ s.memory) = _
  rw [hx]
  rfl

private theorem retireG (s : State) (n : Nat) (d : Reg) (v : BitVec 32) :
    ofPacked (.retired ((Sse2.writeGpr32 s.wide d v).advance n) s.memory) =
      .ok ((Write.gpr d (v.setWidth 64)).commit s n) := by
  change Except.ok (State.mk ⟨({ s.cpu.core with rip := next s n } : X86.State).write d (v.setWidth 64),
    fun r => s.wide.xmm r.toV, s.cpu.mxcsr⟩ s.memory) = _
  simp only [read_wide]
  rfl

private theorem read_sse2 (s : State) (n : Nat) (src : X86.Float.XRM) :
    (sse2Input src).read s n = (Sse2.readSrc s.wide s.memory src).mapError Stop.packed := by
  cases src with
  | reg r => simp only [sse2Input, Input.read, Sse2.readSrc, read_wide]; rfl
  | mem m =>
    simp only [sse2Input, Input.read, Sse2.readSrc, Sse2.load128, Bool.true_and]
    have ha : Sse2.addr m s.wide = (m.effectiveAddress s.cpu.core.read).toNat := rfl
    rw [ha]
    split
    · rfl
    · cases (s.memory.readBytes (m.effectiveAddress s.cpu.core.read).toNat 16).bind X86.Float.ofLe128? <;> rfl

private theorem packed_address (s : State) (n : Nat) (a : SsePacked.Addr) :
    a.ea n s.wide = address s n a := by cases a <;> rfl

private theorem read_packed (s : State) (n : Nat) (src : SsePacked.Src) :
    (packedInput src).read s n = (SsePacked.readSrc true n s.wide s.memory src).mapError Stop.packed := by
  cases src with
  | reg r => simp only [packedInput, Input.read, SsePacked.readSrc, read_wide]; rfl
  | mem a => simp only [packedInput, Input.read, SsePacked.readSrc, packed_address]

private theorem vector (s : State) (n : Nat) (d : XReg) (f : Combine) (arg : Input)
    (v : Except Fault (BitVec 128)) (h : arg.read s n = v.mapError Stop.packed) :
    ofPacked (SsePacked.andThen v fun x =>
      SsePacked.retireX s.wide n s.memory d (f.eval (s.wide.xmm d.toV) x)) =
        (Summary.mk n (.vector d f arg)).eval s := by
  simp only [Summary.eval, Effect.compute, h, read_wide]
  cases v with
  | error => rfl
  | ok => exact retireX s n d _

private theorem withSrc (v : Except Fault (BitVec 128)) (k : BitVec 128 → Features.Result) :
    Sse2.withSrc v k = SsePacked.andThen v k := by cases v <;> rfl

theorem sse2_sound {i : Sse2.Instr} {e : Effect} (h : sse2 i = some e) (n : Nat) (s : State) :
    (Source.sse2 i).exec n s = (Summary.mk n e).eval s := by
  cases i <;> cases h
  case binop op d src =>
    simp only [Source.exec, Sse2.exec, withSrc]
    exact vector s n d (.binary op) _ _ (read_sse2 s n src)
  case pshufd d src imm =>
    simp only [Source.exec, Sse2.exec, withSrc]
    exact vector s n d (.shuffle32 imm) _ _ (read_sse2 s n src)
  case shiftBytes left d imm =>
    simp only [Source.exec, Sse2.exec, Features.Result.pure, read_wide]
    exact retireX s n d _
  case pextrw d r imm =>
    simp only [Source.exec, Sse2.exec, Features.Result.pure, read_wide]
    exact retireG s n d _
  case pinsrw d src imm =>
    cases src with
    | reg =>
      simp only [Source.exec, Sse2.exec, Features.Result.pure, read_wide]
      exact retireX s n d _
    | mem m =>
      simp only [Source.exec, Sse2.exec, Summary.eval, Effect.compute, read16, read_wide]
      have ha : Sse2.addr m s.wide = (m.effectiveAddress s.cpu.core.read).toNat := rfl
      rw [ha]
      cases (s.memory.readBytes (m.effectiveAddress s.cpu.core.read).toNat 2).bind Sse2.ofLe16? with
      | none => rfl
      | some => exact retireX s n d _

theorem packed_sound {i : SsePacked.Instr} {e : Effect} (h : packed i = some e) (n : Nat) (s : State) :
    (Source.packed i).exec n s = (Summary.mk n e).eval s := by
  cases i <;> cases h
  case pint op d src => exact vector s n d (.integer op) _ _ (read_packed s n src)
  case pshuf k d src imm => exact vector s n d (.shuffle k imm) _ _ (read_packed s n src)
  case shufp p d src imm => exact vector s n d (.shufflePair p imm) _ _ (read_packed s n src)
  case logicRip op p d disp => exact vector s n d (.logic op) _ _ (read_packed s n (.mem (.rip disp)))
  case movhlps d r =>
    simp only [Source.exec, SsePacked.Instr.exec, read_wide]
    exact retireX s n d _
  case movHalfLoad high pd d a =>
    simp only [Source.exec, SsePacked.Instr.exec, packed_address, read_wide, SsePacked.readMem,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Summary.eval, Effect.compute]
    cases SsePacked.loadW 64 s.memory (address s n a) with
    | none => rfl
    | some => exact retireX s n d _

end Silmaril.Proofs.Machine.MachineIR.Plan.Vector
