module

public import Silmaril.Elf.Corpus.SqliteStateOps.Defs
public import Silmaril.Semantics.StateOps.Thms

public section
namespace Silmaril.Proofs.Elf.Corpus.SqliteStateOps

open Silmaril.Elf.Corpus.SqliteStateOps
open Silmaril.Semantics.StateOps
open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext
open Silmaril.X86.Ext.Wire (Platform Decoded step)

set_option maxRecDepth 4096

private def storeOp : Decoded :=
  ⟨.canonical (.mov .d (.mem ⟨.rip, none, 0xfdfd6, fun _ => rfl⟩) .rdi),
    [0x89, 0x3d, 0xd6, 0xdf, 0x0f, 0x00]⟩

private theorem execute_store {platform : Platform} {exit : Word} {before : MState}
    (loaded : sharedCacheRegion.LoadedIn before.memory)
    (pc : before.core.rip = BitVec.ofNat 64 sharedCacheSite.address)
    (writable : before.memory.Permitted .write sharedCacheSlot 4) :
    ∃ after, step platform exit before = .retired after ∧ sharedCacheWrite before after := by
  let address : Word := BitVec.ofNat 64 sharedCacheSlot
  let value : Word := (Sz.d.read before.core .rdi).setWidth 64
  obtain ⟨after, written, frame⟩ := storeN_isSome
    (address := address) (k := 4) (v := value) writable
  have fetched : before.memory.fetchBytes before.core.rip.toNat storeOp.length =
      some storeOp.bytes := by
    rw [pc]
    exact loaded 0 6 (by decide)
  have decoded : Wire.decode storeOp.bytes = some storeOp := by decide +kernel
  refine ⟨⟨{ before.core with rip := 0x11736 }, after⟩, ?_, frame⟩
  rw [Wire.step_of_fetch fetched decoded]
  have exec : Wire.exec platform storeOp before.core before.memory =
      .ok { before.core with rip := 0x11736 } after := by
    have dest : before.core.rip + 6 + 0 + (0xfdfd6#32).signExtend 64 = address := by
      rw [pc]
      decide +kernel
    change retire (before.core.rip + 6)
      ((storeN before.memory (before.core.rip + 6 + 0 + (0xfdfd6#32).signExtend 64) 4 value).map
        fun memory => (before.core, memory)) = _
    rw [dest, written, pc]
    rfl
  rw [exec]
  rfl

private def storeModel (platform : Platform) (exit : Word) :
    Model String Machine.SystemV.Abi.CallPlan String Nat Nat MState Unit
      configLayout Nat.add recognize sharedCacheSite where
  obligations before :=
    { placement := sharedCacheRegion.LoadedIn before.memory ∧
        before.core.rip = BitVec.ofNat 64 sharedCacheSite.address
      aliasing := True
      synchronization := True
      reentrancy := True
      concurrency := True
      resolution := True
      ownership := before.memory.Permitted .write sharedCacheSlot 4
      abi := True
      capability := True }
  execute before after _ := step platform exit before = .retired after
  interpret footprint before after _ :=
    footprint = ⟨[⟨sharedCacheSlot, 4, .write⟩], none⟩ ∧ sharedCacheWrite before after
  contract before after _ := sharedCacheWrite before after
  recognizeSound footprint observed := by
    intro before after _ admitted
    have exactFootprint : recognize sharedCacheSite.caller sharedCacheSite.address =
        some ⟨[⟨sharedCacheSlot, 4, .write⟩], none⟩ := by decide +kernel
    obtain ⟨⟨loaded, pc⟩, _, _, _, _, _, writable, _, _⟩ := admitted.1
    obtain ⟨result, stepped, frame⟩ := execute_store (platform := platform) (exit := exit) loaded pc writable
    have same := Wire.Outcome.retired.inj (admitted.2.symm.trans stepped)
    exact ⟨Option.some.inj (observed.symm.trans exactFootprint), same.symm ▸ frame⟩
  contractSound _ _ := fun {_ _ _} admitted => admitted.2.2

theorem sharedCache_step {platform : Platform} {exit : Word} {before : MState}
    (checked : sharedCacheSite.check configLayout Nat.add recognize =
      some ⟨[⟨sharedCacheSlot, 4, .write⟩], none⟩)
    (loaded : sharedCacheRegion.LoadedIn before.memory)
    (pc : before.core.rip = BitVec.ofNat 64 sharedCacheSite.address)
    (writable : before.memory.Permitted .write sharedCacheSlot 4) :
    ∃ after, step platform exit before = .retired after ∧ sharedCacheWrite before after := by
  obtain ⟨after, stepped, _⟩ := execute_store (platform := platform) (exit := exit) loaded pc writable
  have admits : ((storeModel platform exit).obligations before).Hold :=
    ⟨⟨loaded, pc⟩, trivial, trivial, trivial, trivial, trivial, writable, trivial, trivial⟩
  exact ⟨after, stepped, refines_of_check (storeModel platform exit) checked (effect := ()) ⟨admits, stepped⟩⟩

end Silmaril.Proofs.Elf.Corpus.SqliteStateOps
