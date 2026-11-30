module

public import Silmaril.Elf.Corpus.SqliteStateOps.Thms

public section
namespace Silmaril.Elf.Corpus.SqliteStateOps

open Silmaril.Semantics.StateOps
open Silmaril.Machine.SystemV.Abi (CallPlan plan)

theorem sharedCache_abi_plan : plan {} [.integer 4] (some (.integer 4)) 1 false = .ok sharedCacheABI := rfl

theorem mutexEnter_abi_plan : plan {} [.pointer] none 1 false = .ok mutexEnterABI := rfl

-- The selected tail site follows the TEST and conditional branch.
theorem mutexEnter_test : (X86.Ext.Wire.decode mutexEnterRegion.bytes).map (·.instr) =
    some (.canonical (.test .q (.reg .rdi) .rdi)) := by decide +kernel

theorem mutexEnter_branch : (X86.Ext.Wire.decode (mutexEnterRegion.bytes.drop 3)).map (·.instr) =
    some (.canonical (.jcc8 .e 0x0b)) := by decide +kernel

theorem reject_store_width : ({ sharedCacheSite with accesses := [⟨configId, 0x14c, 8, .write⟩] }).check
    configLayout Nat.add recognize = none := by decide +kernel

theorem reject_store_direction : ({ sharedCacheSite with accesses := [⟨configId, 0x14c, 4, .read⟩] }).check
    configLayout Nat.add recognize = none := by decide +kernel

theorem reject_storage_binding : sharedCacheSite.check { configLayout with storage := fun _ => some (configBase + 4) }
    Nat.add recognize = none := by decide +kernel

theorem reject_out_of_bounds : ({ sharedCacheSite with accesses := [⟨configId, configSize, 4, .write⟩] }).footprint
    configLayout Nat.add = none := by decide +kernel

theorem reject_omitted_transfer :
    ({ mutexEnterSite with imported := none } : Site String CallPlan String).check
      configLayout Nat.add recognize = none := by decide +kernel

theorem reject_interior_address :
    recognize mutexEnterSite.caller (mutexEnterSite.address + 1) = none := by decide +kernel

theorem reject_wrong_caller : ({ sharedCacheSite with caller := mutexEnterSite.caller }).check
    configLayout Nat.add recognize = none := by decide +kernel

theorem contract_label_is_specification :
    let operation := { mutexEnterOperation with contract := "other-contract/v1" }
    ({ mutexEnterSite with imported := some (.tail, operation) }).check configLayout Nat.add recognize =
      mutexEnterSite.check configLayout Nat.add recognize := rfl

end Silmaril.Elf.Corpus.SqliteStateOps
