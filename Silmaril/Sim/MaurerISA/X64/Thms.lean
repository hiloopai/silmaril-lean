module

public import Silmaril.Sim.MaurerISA.X64.Defs
public import Silmaril.Sim.MaurerISA.Fragment.Thms

/-! Exact execution of register blocks, including flags, RIP and all of memory. -/

public section

namespace Silmaril.Sim.MaurerISA.X64

open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext Silmaril.Machine

variable (exit : Word)

theorem run_clocked (n : Nat) (s : MState) :
    (read ((isa exit).clocked.run (List.replicate n ()) (store (.live s)))).live? =
      Execution.run (stepOpt exit) n s :=
  (isa exit).run_clocked (stepOpt exit) (fun _ => rfl) n s

theorem returns_iff (s t : MState) :
    Returns exit s t ↔
      ∃ mid n, read ((isa exit).clocked.run (List.replicate n ()) (store (.live s))) =
        .halt mid (.returned t) := by
  rw [Returns, exists_comm]
  exact exists_congr fun mid =>
    ((isa exit).reaches_halt (stepOpt exit) (fun _ => rfl) s mid (.returned t) rfl).symm

theorem ud2 (s : MState) (tail : List Instr) :
    (isa exit).decoded.run (.ud2 :: tail) (store (.live s)) = store (.halt s .trapped) :=
  (isa exit).run_halt tail s .trapped

variable (m : Silmaril.Process.Memory)

theorem execute_base (i : Silmaril.X86.Instr) (s : Silmaril.X86.State) :
    execute exit (ofInstr i) ⟨s, m⟩ = .retired ⟨Silmaril.X86.step i s, m⟩ := by
  have h : ofInstr i ≠ .ret := by cases i <;> simp [ofInstr]
  simp [execute, exec_ofInstr, h]

theorem base_step (i : Silmaril.X86.Instr) (s : Silmaril.X86.State) :
    ((isa exit).fragment base).step (ofInstr i) (start m s) =
      some (start m (Silmaril.X86.step i s)) := by
  change (if base (ofInstr i) then some (store (advance next (execute exit (ofInstr i))
    (.live ⟨s, m⟩))) else none) = _
  simp [base, advance, execute_base, next, start]

theorem base_run (w : List Silmaril.X86.Instr) (s : Silmaril.X86.State) :
    ((isa exit).fragment base).run (w.map ofInstr) (start m s) =
      some (start m (Block.run Silmaril.X86.step w s)) :=
  (isa exit).fragment_block base ofInstr Silmaril.X86.step (start m) (base_step exit m) w s

theorem decoded_base_run (w : List Silmaril.X86.Instr) (s : Silmaril.X86.State) :
    (isa exit).decoded.run (w.map ofInstr) (start m s) =
      start m (Block.run Silmaril.X86.step w s) :=
  (isa exit).decoded_of_fragment base (base_run exit m w s)

end Silmaril.Sim.MaurerISA.X64
