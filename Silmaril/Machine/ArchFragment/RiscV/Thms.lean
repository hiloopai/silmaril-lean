module

public import Silmaril.Machine.ArchFragment.RiscV.Defs
import Silmaril.Proofs.Machine.ArchFragment.RiscV

/-!
# The RV64I architecture fragment agrees with the local RV64 model

* `footprint_zero`: `x0` is in no footprint.
* `sem_eq`: on the whole state, each instruction is `Ext.Compute.step` of the existing model with
  the PC left alone; `compute_step_eq` is the converse reading, with the four-byte PC advance.
  On `ADD` and `ADDI`, `Ext.Compute.step` is `RiscV.step` (`Ext.Compute.step_base`).
* `sem_pc`, `sem_read_dest`, `sem_read_other`: the PC is untouched, the destination gets the
  value (unless it is `x0`) and every other register keeps its value.
-/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.RiscV

open Silmaril.RiscV (Reg Word)

theorem footprint_zero (i : InstId) : i.footprint 0#5 = false :=
  Proofs.Machine.ArchFragment.RiscV.footprint_zero i

theorem sem_eq (i : InstId) (s : Silmaril.RiscV.State) :
    arch.sem i s = { i.toCompute.step s with pc := s.pc } :=
  Proofs.Machine.ArchFragment.RiscV.sem_eq i s

theorem compute_step_eq (i : InstId) (s : Silmaril.RiscV.State) :
    i.toCompute.step s = { arch.sem i s with pc := s.pc + 4 } := by
  rw [sem_eq]; rfl

@[simp] theorem sem_pc (i : InstId) (s : Silmaril.RiscV.State) : (arch.sem i s).pc = s.pc := by
  rw [sem_eq]

theorem sem_read_dest (i : InstId) (s : Silmaril.RiscV.State) (h : i.dest ≠ 0#5) :
    (arch.sem i s).read i.dest = i.toCompute.value s := by
  have hd : i.toCompute.dest = i.dest := by cases i <;> rfl
  have := Silmaril.RiscV.Ext.Compute.step_read_dest i.toCompute s (hd ▸ h)
  rw [hd] at this
  rw [sem_eq]
  exact this

theorem sem_read_other (i : InstId) (s : Silmaril.RiscV.State) (r : Reg) (h : r ≠ i.dest) :
    (arch.sem i s).read r = s.read r := by
  have hd : i.toCompute.dest = i.dest := by cases i <;> rfl
  rw [sem_eq]
  exact Silmaril.RiscV.Ext.Compute.step_read_other i.toCompute s r (hd ▸ h)

end Silmaril.Machine.ArchFragment.RiscV
