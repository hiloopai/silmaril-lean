module

public import Silmaril.Machine.MachineIR.Plan.Integer.Defs

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Integer
open Silmaril.Machine.MachineIR.Plan.Integer
open Silmaril.Machine.MachineIR (State)
open Silmaril.Process (Memory)

theorem run_bind (p : Effect) (g : Summary) (m : Memory) :
    (p.bind g).run m = (p.run m).bind fun (c, t) => (g c).run t := by
  induction p generalizing m with
  | done | stop => rfl
  | load a b k ih =>
    simp only [Effect.bind, Effect.run]
    cases X86.Ext.loadN m a b with
    | none => rfl
    | some x => exact ih x m
  | store a b x k ih =>
    simp only [Effect.bind, Effect.run]
    cases X86.Ext.storeN m a b x with
    | none => rfl
    | some t => exact ih t
  | locked a b u k ih =>
    simp only [Effect.bind, Effect.run]
    cases X86.Ext.loadN m a b with
    | none => rfl
    | some x =>
      simp only
      cases X86.Ext.storeN m a b (u x) with
      | none => rfl
      | some t => exact ih x t

theorem eval_seq (f g : Summary) (s : State) :
    (f.seq g).eval s = (f.eval s).bind g.eval := by
  unfold Summary.eval Summary.seq
  rw [run_bind]
  cases (f s.cpu.core).run s.memory with
  | error => rfl
  | ok v => cases v; rfl

theorem frame {p : Summary} {s t : State} (h : p.eval s = .ok t) :
    t.cpu.xmm = s.cpu.xmm ∧ t.cpu.mxcsr = s.cpu.mxcsr := by
  unfold Summary.eval at h
  cases hr : (p s.cpu.core).run s.memory <;> rw [hr] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem rep_progress {i : X86.Str9D.Str} {n : Nat} {s t : State}
    (rep : i.rep = true) (nz : s.cpu.core.read .rcx ≠ 0)
    (h : ((string i).withLength n).eval s = .ok t) :
    t.cpu.core.read .rcx = s.cpu.core.read .rcx - 1 ∧
    t.cpu.core.rip = (if s.cpu.core.read .rcx - 1 = 0 then
      s.cpu.core.rip + BitVec.ofNat 64 n else s.cpu.core.rip) ∧
    Memory.WritesOnly s.memory t.memory (s.cpu.core.read .rdi).toNat i.width := by
  simp only [Summary.eval, Builder.withLength, string, rep, true_and, nz, ↓reduceIte] at h
  split at h
  · simp only [Effect.run] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i m hw
        cases h
        refine ⟨?_, ?_, X86.Ext.storeN_writesOnly hw⟩ <;>
          simp [advance, rep, X86.State.read, X86.State.write, ite_not]
        rfl
  · simp only [Effect.run] at h
    split at h
    · cases h
    · rename_i m hw
      cases h
      refine ⟨?_, ?_, X86.Ext.storeN_writesOnly hw⟩ <;>
        simp [advance, rep, X86.State.read, X86.State.write, ite_not]
      rfl

theorem stackOr_summary : summarize stackOr.op = some stackPlan := by
  change some ((lockOr .q (.ofReg .rsp none 0) 0).withLength 6) = some stackPlan
  congr 1
  funext c
  simp [Builder.withLength, lockOr, stackPlan, X86.Ext.Mem.addr, X86.Ext.Mem.ofReg,
    X86.Ext.Base.value, X86.Ext.Sz.bytes]
  constructor <;> funext x
  · exact BitVec.or_zero
  · exact congrArg (fun v : X86.Word => finish c (c.rip + 6) (X86.Ext.logicFlagsN v)) BitVec.or_zero

end Silmaril.Proofs.Machine.MachineIR.Plan.Integer
