module

public import Silmaril.Sim.MaurerISA.Examples.Defs
public import Silmaril.Sim.MaurerISA.RV64.Thms
public import Silmaril.Sim.MaurerISA.X64.Thms

public section

namespace Silmaril.Sim.MaurerISA.Proofs

open Silmaril.Machine

private theorem image_slice (bytes : List (BitVec 8)) (offset count : Nat)
    (fits : bytes.length ≤ 0x1000) (pos : 0 < count) (bound : offset + count ≤ bytes.length) :
    (image bytes).fetchBytes (0x1000 + offset) count = some ((bytes.drop offset).take count) := by
  have allBytes : (image bytes).fetchBytes 0x1000 bytes.length = some bytes := by
    apply Silmaril.Process.Memory.readWith_eq
    · exact Silmaril.Process.Memory.permitted_of_region _ .execute _ _
        ⟨0x1000, 0x1000, ⟨true, false, true⟩⟩ (by simp [image]) rfl (by decide)
        (by unfold Silmaril.Process.addressLimit; omega) (by decide) (Nat.add_le_add_left fits _)
    · exact fun i hi => Silmaril.Process.Memory.install_get _ _ _ _ hi
  exact Silmaril.RiscV.Ext.MemoryLemmas.readWith_slice allBytes offset count pos bound

section RV

open Silmaril.RiscV RV64.Example

theorem rv_answer (s : State) : (Block.run step code s).read 10#5 = 42#64 := by
  change (step second (step first s)).read second.dest = _
  rw [step_read_dest _ _ (by decide)]
  change (step first s).read first.dest + _ = _
  rw [step_read_dest _ _ (by decide)]
  rfl

theorem rv_fetches : RV64.isa.Fetches word (.live initial) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, trivial⟩
  · exact image_slice bytes 0 4 (by decide) (by decide) (by decide)
  · exact image_slice bytes 4 4 (by decide) (by decide) (by decide)

end RV

section X

open Silmaril.X86 X64.Example

theorem x_answer (s : State) : (Block.run step code s).read .rax = 42#64 := by
  change (step (.aluI .add .rax 2#32) (step (.movRI .rax 40#32) s)).read .rax = _
  rw [step_aluI_read_dst _ _ _ _ (by decide), step_movRI_read_dst]
  rfl

theorem x_fetches (exit : Word) : (X64.isa exit).Fetches word (.live initial) := by
  have h : (X64.isa exit).step (Ext.ofInstr first) (.live initial) =
      .live ⟨step first initial.core, image bytes⟩ := by
    simp only [Bridge.step, X64.isa, initial, advance, X64.execute_base, X64.next]
  change (X64.isa exit).fetched (Ext.ofInstr first) initial ∧
    (X64.isa exit).Fetches [Ext.ofInstr second] ((X64.isa exit).step (Ext.ofInstr first) _)
  rw [h]
  refine ⟨?_, ?_, trivial⟩
  · exact image_slice bytes 0 7 (by decide) (by decide) (by decide)
  · exact image_slice bytes 7 7 (by decide) (by decide) (by decide)

end X
end Silmaril.Sim.MaurerISA.Proofs
