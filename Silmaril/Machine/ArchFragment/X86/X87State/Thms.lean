module

public import Silmaril.Machine.ArchFragment.X86.X87State.Defs
public import Silmaril.Machine.ArchFragment.X87State.Thms
public import Silmaril.Numeric.Ieee754.X87Extended80.Thms

/-! # Exact storage, stack and CPU frame correspondence -/

public section

namespace Silmaril.Machine.ArchFragment.X87State

open Silmaril.Numeric.Ieee754 (X87Extended80)
open Silmaril.X86.Features (X87)
open Silmaril.X86.Features.Fpu

variable (x : X87) (s : State) (cpu : Silmaril.X86.Features.State)

theorem project_words : (project x).status = x.status ∧ (project x).control = x.control ∧
    (project x).tag = x.tag := ⟨rfl, rfl, rfl⟩

theorem project_reg (p : Fin 8) : ((project x).read p).toBits = x.regs p :=
  X87Extended80.toBits_ofBits _

@[simp] theorem rebuild_project : rebuild (project x) = x :=
  congrArg (fun regs => { x with regs }) (funext (project_reg x))

@[simp] theorem project_rebuild : project (rebuild s) = s :=
  congrArg (fun read => { s with toBank := ⟨read⟩ })
    (funext fun p => X87Extended80.ofBits_toBits (s.read p))

@[simp] theorem project_install : project (install cpu s).x87 = s := project_rebuild s

@[simp] theorem install_project : install cpu (project cpu.x87) = cpu := by
  unfold install
  rw [rebuild_project]
  rfl

theorem install_frame : (install cpu s).core = cpu.core ∧ (install cpu s).zmm = cpu.zmm ∧
    (install cpu s).k = cpu.k ∧ (install cpu s).mxcsr = cpu.mxcsr := ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem project_st (i : Fin 8) : (project x).st i = .ofBits (x.st i) := rfl

@[simp] theorem project_empty (i : Fin 8) : (project x).empty i = X87Ops.empty x i := rfl

@[simp] theorem project_pending : (project x).pending = X87Ops.pendingMF x := rfl

theorem rebuild_writeSt (i : Fin 8) (v : X87Extended80) :
    rebuild (s.writeSt i v) = X87Ops.writeSt (rebuild s) i v.toBits := rebuild_project _

theorem rebuild_push (v : X87Extended80) :
    rebuild (s.push v) = X87Ops.push (rebuild s) v.toBits := rebuild_project _

theorem rebuild_pop : rebuild s.pop = X87Ops.pop (rebuild s) := rebuild_project _

theorem push_top (v : X87Extended80) : (s.push v).top = s.top - 1 := by
  rw [State.top, rebuild_push, X87Ops.push]
  rw [show ∀ x, (X87Ops.writeSt x 0 v.toBits).top = x.top from fun _ => rfl, X87.top_setTop]
  rfl

theorem pop_top : s.pop.top = s.top + 1 := by
  rw [State.top, rebuild_pop, X87Ops.pop, X87.top_setTop]
  rfl

theorem pop_bank : s.pop.toBank = s.toBank := by
  change (project (rebuild s)).toBank = s.toBank
  rw [project_rebuild]

end Silmaril.Machine.ArchFragment.X87State
