module

public import Silmaril.Machine.MemInterface.Logged.Byte.Defs

public section

namespace Silmaril.Proofs.Machine.MemInterface.Logged.Byte

open Silmaril.Machine.MemInterface Logged.Byte V2.X86 V2.X86.Bridge
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

variable {Tid : Type} (t : Tid) (m : Mem) (a : BitVec 64)

/-- Both a successful read and a read abort are admitted by the SC bridge. -/
theorem read_sc :
    let z := mapped.step m (read a)
    scHandler t (read a).val m z.1 z.2 := by
  cases h : m a.toNat <;>
    simp only [mapped, Logged.Byte.read, x86Config, x86BaseConfig,
      V2.Fence.BaseConfig.withBarrier, h]
  · refine ⟨rfl, rfl, ?_⟩
    change readMem m a.toNat 1 = none
    simp [readMem, h]
  · rename_i v
    refine ⟨rfl, rfl, ?_⟩
    change readMem m a.toNat 1 = some [v]
    simp [readMem, h]

/-- The same store reply and successor are admitted exactly when the byte is mapped. -/
theorem write_sc_iff (b : UInt8) :
    let z := mapped.step m (write a b)
    scHandler t (write a b).val m z.1 z.2 ↔ m a.toNat ≠ none := by
  cases h : m a.toNat <;>
    simp only [mapped, write, x86Config, x86BaseConfig, V2.Fence.BaseConfig.withBarrier, h]
  · exact ⟨fun bad => (nomatch bad.2.1), fun bad => (bad rfl).elim⟩
  · exact ⟨fun _ => by simp, fun _ => ⟨rfl, rfl, rfl⟩⟩

end Silmaril.Proofs.Machine.MemInterface.Logged.Byte
