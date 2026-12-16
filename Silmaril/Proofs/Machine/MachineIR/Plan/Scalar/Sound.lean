module

public import Silmaril.Machine.MachineIR.Plan.Scalar.Defs

/-! Agreement with the scalar ISA and the RIP-relative MachineIR operand adapter. -/

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Scalar
open Silmaril.Machine.MachineIR
open Silmaril.Machine.MachineIR.Plan.Scalar
open Silmaril.X86.Float hiding State Result

private theorem signal_eq (m : MXCSR) (d : Detected) :
    signal m d = if m.faults d then .error (m.faultRecord d) else .ok (m.record d.all) := by
  unfold signal MXCSR.faults MXCSR.faultRecord
  cases m.unmasked d.pre <;> cases m.unmasked d.post <;> rfl

private theorem finish_eq (i : Instr) (s : X86.Float.State) (mem : Process.Memory) (d : Detected)
    (u : X86.Float.State → X86.Float.State) :
    finish i s mem d u =
      if s.mxcsr.faults d then .fault (.simd (s.mxcsr.faultRecord d))
      else .commit (advance i { u s with mxcsr := s.mxcsr.record d.all }) mem := by
  rw [finish, signal_eq]
  cases s.mxcsr.faults d <;> rfl

theorem eval_scalar (i : Instr) (n : Nat) (s : State) :
    (Op.prim (.scalar i) n).eval s = (scalar i).eval s := by
  cases i <;>
    simp only [Op.eval, Source.exec, Instr.exec, scalar, Summary.eval, Formula.delta,
      LaneArg.read, reading, LaneUse.delta, readLane.eq_2, guarded, finish_eq,
      Bool.false_eq_true, ↓reduceIte]
  all_goals repeat' first | rfl | split <;> simp only [*]

/-- Eliminate the scratch register before reasoning about any numerical result. -/
private theorem scratch_addr (s : X86.Float.State) (disp : BitVec 32) :
    ({ base := .rax, disp } : X86.Mem).addr
        { s with core := s.core.write .rax (s.core.rip + 8) } =
      (s.core.rip + (8 + disp.signExtend 64)).toNat := by
  simp only [X86.Mem.addr, X86.Mem.effectiveAddress, X86.State.read_write_same,
    BitVec.add_assoc]
  rw [show (0 : X86.Word) + disp.signExtend 64 = _ from BitVec.zero_add _]

theorem eval_relative (i : ScalarRead) (n : Nat) (s : State) :
    (Op.prim (.relative i) n).eval s = (relative i).eval s := by
  rcases i with ⟨kind, dst, disp⟩
  cases kind <;>
    simp only [Op.eval, Source.exec, ScalarRead.exec, Instr.exec, readLane, scratch_addr,
      relative, Summary.eval, Formula.delta, LaneArg.read, reading, LaneUse.delta,
      guarded, finish_eq, X86.Float.State.readX]
  all_goals cases loadLane .double s.memory (s.cpu.core.rip + (8 + disp.signExtend 64)).toNat
  all_goals try rfl
  case binary.some op y =>
    simp only
    cases op.kind <;> simp only <;> split_ifs <;> simp only [*, ↓reduceIte] <;> rfl
  case compare.some y =>
    simp only
    split_ifs <;> simp only [*, ↓reduceIte] <;> rfl

theorem summarize?_sound {op : Op} {p : Summary} (h : summarize? op = some p) (s : State) :
    op.eval s = p.eval s := by
  unfold summarize? at h
  split at h
  · cases h; apply eval_scalar
  · cases h; apply eval_relative
  · cases h

theorem foldlM_eval {ops : List Op} {ps : List Summary} (h : ops.mapM summarize? = some ps)
    (s : State) :
    ops.foldlM (fun t op => op.eval t) s = ps.foldlM (fun t p => p.eval t) s := by
  induction ops generalizing ps s with
  | nil => cases h; rfl
  | cons op ops ih =>
    rw [List.mapM_cons] at h
    cases hp : summarize? op <;> rw [hp] at h
    · cases h
    · cases hs : ops.mapM summarize? <;> rw [hs] at h
      · cases h
      · cases h
        rw [List.foldlM_cons, List.foldlM_cons, summarize?_sound hp]
        cases Summary.eval _ s
        · rfl
        · apply ih hs

theorem read_after_store {s : State} {d : Delta} {p : Precision} {a : X86.Mem} {src : X86.XReg}
    (h : (Formula.store p a src).delta s = .ok d) (n : Nat) :
    (LaneArg.operand (.mem a)).read p (d.apply n s) =
      if s.memory.checkSpan .read (a.addr s.cpu) p.bytes then some (lane p (s.cpu.readX src))
      else none := by
  unfold Formula.delta at h
  cases hw : s.memory.writeBytes (a.addr s.cpu) (encodeLane p (lane p (s.cpu.readX src))) with
  | none => simp [hw, reading] at h
  | some mem =>
    simp only [hw, reading, Except.ok.injEq] at h
    subst d
    change loadLane p mem (a.addr s.cpu) = _
    split
    · rename_i hr
      have he : (Instr.store p a src).exec s.cpu s.memory =
          .commit (advance (.store p a src) s.cpu) mem := by simp only [Instr.exec, hw]
      exact exec_store_loadLane he hr
    · rename_i hr
      have noRead : ¬ mem.Permitted .read (a.addr s.cpu) p.bytes := fun h =>
        hr (permitted_of_regions (Process.Memory.writeBytes_writesOnly hw).1.symm h)
      exact loadLane_eq_none_iff.mpr (by
        unfold Process.Memory.readBytes Process.Memory.readWith
        exact ite_eq_right noRead)

end Silmaril.Proofs.Machine.MachineIR.Plan.Scalar
