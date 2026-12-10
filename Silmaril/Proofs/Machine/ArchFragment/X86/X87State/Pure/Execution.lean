module

public import Silmaril.Machine.ArchFragment.X86.X87State.Pure.Defs
public import Silmaril.Machine.ArchFragment.X86.X87State.Thms
public import Silmaril.Machine.ArchFragment.X86.Fchs.Extended80.Thms

/-! # Removing the CPU frame from register instructions -/

public section

namespace Silmaril.Proofs.Machine.ArchFragment.X86.X87State

open Silmaril.Machine.ArchFragment.X87State
open Silmaril.Machine.ArchFragment.X86 (fchsX87 fchs_exec fchs_sem)
open Silmaril.X86.Features (X87)
open Silmaril.X86.Features.Fpu Silmaril.X86.Features.Fpu.X87Ops

variable (cpu : Silmaril.X86.Features.State) (len : Nat) (mem : Silmaril.Process.Memory)

theorem push_eq (v : BitVec 80) (e : Exc) (d : Bool) :
    commit cpu len mem (pushLocal cpu.x87 v e d) = pushValue cpu len mem v e d := by
  simp only [pushLocal, pushValue]
  split
  · cases dispose cpu.x87 { ie := true, sf := true } false <;>
      simp only [commit, install, rebuild_project, retireX]
  · cases dispose cpu.x87 (if d then e else { e with de := false }) false <;>
      simp only [commit, install, rebuild_project, retireX]

private theorem finish_eq (dst : Fin 8) (o : Out) (p : Bool) :
    commit cpu len mem (finishLocal cpu.x87 dst o p) = finishReg cpu len mem cpu.x87 dst o p := by
  simp only [finishLocal, finishReg]
  cases dispose cpu.x87 (effective cpu.x87 o.exc o.tiny) false <;>
    simp only [commit, install, rebuild_project, retireX]

private theorem arith_eq (op : Arith) (dst src : Fin 8) (p : Bool) :
    commit cpu len mem (arithLocal cpu.x87 op dst src p) = arithRegs cpu len mem op dst src p := by
  simp only [arithLocal, arithRegs]
  cases precision cpu.x87 with
  | none => rfl
  | some _ => exact finish_eq ..

theorem fchs_eq (s : State) : PureOp.fchs.eval s = signChange (rebuild s) := by
  simp only [PureOp.eval, PureOp.instr, Instr.waits, Bool.true_and]
  split
  · rename_i h
    simp only [signChange, fchsX87, h, ↓reduceIte]
  · rfl

theorem pure_exec (i : PureOp) :
    commit cpu len mem (i.eval (project cpu.x87)) = exec i.instr len cpu mem := by
  by_cases h : i = .fchs
  · subst i
    rw [fchs_eq, rebuild_project, PureOp.instr, fchs_exec, fchs_sem]
    unfold signChange
    cases fchsX87 cpu.x87 <;> simp [commit, install, Silmaril.Machine.ArchFragment.X86.retire]
  simp only [PureOp.eval, rebuild_project, exec]
  split
  · rfl
  cases i with
  | fchs => exact (h rfl).elim
  | fldSt j =>
    simp only [PureOp.instr, execBody]
    split <;> exact push_eq ..
  | fstSt j p => exact finish_eq ..
  | arithSt0 op j => exact arith_eq ..
  | arithSti op j p => exact arith_eq ..
  | fninit | fnclex | fwait | fincstp | fdecstp =>
    simp only [PureOp.instr, execBody, retireX, commit, install, rebuild_project]

end Silmaril.Proofs.Machine.ArchFragment.X86.X87State
