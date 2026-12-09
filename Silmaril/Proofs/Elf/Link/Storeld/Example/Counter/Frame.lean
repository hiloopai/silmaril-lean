module

public import Silmaril.Elf.Link.Storeld.Example.Counter.Binary.Defs
public import Silmaril.Elf.Link.Storeld.Loader.Thms

@[expose] public section

set_option autoImplicit false

namespace Silmaril.Proofs.Elf.Link.Storeld.Example.Counter

open Silmaril.Elf.Link.Storeld
open Silmaril.Elf.Link.Storeld.Example
open Silmaril.Elf.Link.DynElf.Elf (Phdr)
open Silmaril.Elf.Link.Dyn.Proc (PState)
open Silmaril.Elf.Link.Dyn.LibMod (KeepsR)
open Silmaril.Process (Memory)
open Silmaril.X86

private def rwData : Phdr := ⟨1, 6, 0x1000, 0x2000, 24, 32⟩

private theorem rw_mem : rwData ∈ counterImage.loads := by decide +kernel

theorem owns {k : Nat} (hk : k < 8) :
    counterImage.owns counterBase (counterAddr.toNat + k) := by
  refine ⟨rwData, rw_mem, 0x2000 + k, ⟨Nat.le_add_right _ _, ?_, ?_, ?_⟩⟩
  · change 0x2000 + k < 0x2000 + 32
    omega
  · change 0x502000 + k = 0x500000 + (0x2000 + k)
    omega
  · change (true && !decide (0x1000 ≤ 0x2000 + k ∧ 0x2000 + k < 0x2000)) = true
    simp

theorem keeps_value {s t : PState} {n : Word}
    (keeps : KeepsR (counterImage.owns counterBase) s.m.memory t.m.memory)
    (value : counterValue s = some n) : counterValue t = some n := by
  unfold counterValue Ext.loadN at value ⊢
  cases read : s.m.memory.readBytes counterAddr.toNat 8 with
  | none => simp [read] at value
  | some bytes =>
    have permitted := Memory.readWith_permitted read
    rw [Memory.Permitted, Memory.checkSpan_iff] at permitted
    have length := Memory.readWith_length read
    have target : t.m.memory.readBytes counterAddr.toNat 8 = some bytes := by
      rw [← length]
      apply Memory.readWith_eq
      · rw [length, Memory.Permitted, Memory.checkSpan_iff]
        refine ⟨permitted.1, permitted.2.1, fun k hk => ?_⟩
        rw [(keeps _ (owns hk)).2 .read]
        exact permitted.2.2 k hk
      · intro k hk
        have bound : k < 8 := length ▸ hk
        rw [(keeps _ (owns bound)).1
          (permitted.2.2 k bound)]
        exact Memory.readWith_get read k hk
    simpa only [target, read] using value

end Silmaril.Proofs.Elf.Link.Storeld.Example.Counter
