module

public import Silmaril.Machine.ArchFragment.RiscV.Defs

/-!
# Proofs: the RV64I architecture fragment agrees with the local RV64 model

Restated in `Silmaril/Machine/ArchFragment/RiscV/Thms.lean`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.ArchFragment.RiscV

open Silmaril.Machine Silmaril.Machine.ArchFragment Silmaril.Machine.ArchFragment.RiscV
open Silmaril.RiscV (Reg Word)

/-- The typed-key frame of an instruction's footprint (`Arch.sem_eq_subset`). -/
abbrev keyFrame (i : InstId) :=
  fields.comp (RegisterFrame.subset schema.Val fun k => i.footprint k = true)

theorem footprint_zero (i : InstId) : i.footprint 0#5 = false := by
  simp [InstId.footprint]

/-- On an operand, the read of the footprint is the architectural read. -/
theorem read_get (i : InstId) (s : Silmaril.RiscV.State) {r : Reg} (hr : i.operands r = true) :
    readReg ((keyFrame i).get s) r = s.read r := by
  show (if h : i.footprint r = true then s.regs r else 0) = s.read r
  by_cases h0 : r = 0#5
  · subst h0
    simp [Silmaril.RiscV.State.read, footprint_zero]
  · have h : i.footprint r = true := by simp [InstId.footprint, h0, hr]
    simp [h, Silmaril.RiscV.State.read, h0]

theorem value_get (i : InstId) (s : Silmaril.RiscV.State) :
    i.value (readReg ((keyFrame i).get s)) = i.toCompute.value s := by
  cases i with
  | add rd rs1 rs2 =>
    simp only [InstId.value, InstId.toCompute, Silmaril.RiscV.Ext.Compute.value,
      Silmaril.RiscV.Instr.value]
    rw [read_get _ s (r := rs1) (by simp [InstId.operands]),
      read_get _ s (r := rs2) (by simp [InstId.operands])]
  | addi rd rs1 imm =>
    simp only [InstId.value, InstId.toCompute, Silmaril.RiscV.Ext.Compute.value,
      Silmaril.RiscV.Instr.value]
    rw [read_get _ s (r := rs1) (by simp [InstId.operands])]
  | addw rd rs1 rs2 =>
    simp only [InstId.value, InstId.toCompute, Silmaril.RiscV.Ext.Compute.value]
    rw [read_get _ s (r := rs1) (by simp [InstId.operands]),
      read_get _ s (r := rs2) (by simp [InstId.operands])]

theorem dest_toCompute (i : InstId) : i.toCompute.dest = i.dest := by
  cases i <;> rfl

theorem dest_operand (i : InstId) : i.operands i.dest = true := by
  cases i <;> simp [InstId.operands, InstId.dest]

theorem writeReg_apply {F : Reg → Bool} (l : schema.Storage F) (r : Reg) (v : Word)
    (k : {k // F k = true}) : writeReg l r v k = if k.1 = r then v else l k := by
  unfold writeReg
  split
  · rename_i h
    by_cases hk : k.1 = r
    · obtain ⟨k, hk'⟩ := k
      subst hk
      simp
    · rw [Function.update_of_ne (fun e => hk (congrArg Subtype.val e))]
      simp [hk]
  · rename_i h
    have hk : k.1 ≠ r := fun e => h (e ▸ k.2)
    simp [hk]

theorem sem_eq (i : InstId) (s : Silmaril.RiscV.State) :
    arch.sem i s = { i.toCompute.step s with pc := s.pc } := by
  refine (congrFun (Arch.sem_eq_subset arch i) s).trans ?_
  show (keyFrame i).put s (step i ((keyFrame i).get s)) = _
  rw [comp_subset_put]
  simp only [step, value_get, Silmaril.RiscV.Ext.Compute.step, dest_toCompute]
  generalize i.toCompute.value s = v
  obtain ⟨regs, pc⟩ := s
  simp only [fields, Silmaril.RiscV.State.write]
  have hz : i.footprint 0#5 = false := footprint_zero i
  by_cases h0 : i.dest = 0#5
  · simp only [h0, ↓reduceIte]
    congr 1
    funext r
    by_cases hf : i.footprint r = true
    · have hr : r ≠ 0#5 := fun e => by simp [e, hz] at hf
      simp only [hf, dite_true]
      refine (writeReg_apply _ _ _ ⟨r, hf⟩).trans ?_
      dsimp only
      simp only [hr, ↓reduceIte]
      rfl
    · simp [hf]
  · simp only [h0, ↓reduceIte]
    congr 1
    funext r
    by_cases hf : i.footprint r = true
    · simp only [hf, dite_true, Machine.RegisterFile.write]
      refine (writeReg_apply _ _ _ ⟨r, hf⟩).trans ?_
      split <;> rfl
    · have hr : r ≠ i.dest := fun e => by
        subst e
        simp [InstId.footprint, h0, dest_operand] at hf
      simp [hf, hr, Machine.RegisterFile.write]

end Silmaril.Proofs.Machine.ArchFragment.RiscV
