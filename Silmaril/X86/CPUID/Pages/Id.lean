module

public import Silmaril.X86.CPUID.Pages.Defs

/-! # CPUID functions allocated by the manuals in the page survey -/

@[expose] public section

namespace Silmaril.X86.CPUID.Pages

/-- Distinct function identifiers even when two functions share a layout. -/
inductive PageId where
  | maximumBasic
  | versionInfo
  | legacyCacheDescriptors
  | serialNumber
  | deterministicCache
  | monitor
  | thermal
  | structuredFeatures
  | directCacheAccess
  | perfmon
  | topology
  | xsave
  | platformQuality
  | allocation
  | sgx
  | processorTrace
  | timing
  | processorFrequency
  | soc
  | deterministicAddressTranslation
  | keyLocker
  | hybrid
  | pconfig
  | lbr
  | tile
  | tmul
  | topologyV2
  | historyReset
  | tdx
  | extendedPerfmon
  | avx10
  | asymmetricMonitoring
  | asymmetricAllocation
  | extendedMaximum
  | extendedFeatures
  | brandString0
  | brandString1
  | brandString2
  | amdL1CacheInfo
  | extendedCacheInfo
  | powerManagement
  | addressWidth
  | svm
  | tlb1GB
  | optimizations
  | ibs
  | lwp
  | amdDeterministicCache
  | amdTopology
  | sev
  | amdQos
  | amdFeatures2
  | amdPerfmon
  | multiKey
  | sev2
  | amdTopologyV2
  deriving DecidableEq, Repr

namespace PageId

def leaf : PageId → UInt32
  | .maximumBasic => 0x00
  | .versionInfo => 0x01
  | .legacyCacheDescriptors => 0x02
  | .serialNumber => 0x03
  | .deterministicCache => 0x04
  | .monitor => 0x05
  | .thermal => 0x06
  | .structuredFeatures => 0x07
  | .directCacheAccess => 0x09
  | .perfmon => 0x0A
  | .topology => 0x0B
  | .xsave => 0x0D
  | .platformQuality => 0x0F
  | .allocation => 0x10
  | .sgx => 0x12
  | .processorTrace => 0x14
  | .timing => 0x15
  | .processorFrequency => 0x16
  | .soc => 0x17
  | .deterministicAddressTranslation => 0x18
  | .keyLocker => 0x19
  | .hybrid => 0x1A
  | .pconfig => 0x1B
  | .lbr => 0x1C
  | .tile => 0x1D
  | .tmul => 0x1E
  | .topologyV2 => 0x1F
  | .historyReset => 0x20
  | .tdx => 0x21
  | .extendedPerfmon => 0x23
  | .avx10 => 0x24
  | .asymmetricMonitoring => 0x27
  | .asymmetricAllocation => 0x28
  | .extendedMaximum => 0x80000000
  | .extendedFeatures => 0x80000001
  | .brandString0 => 0x80000002
  | .brandString1 => 0x80000003
  | .brandString2 => 0x80000004
  | .amdL1CacheInfo => 0x80000005
  | .extendedCacheInfo => 0x80000006
  | .powerManagement => 0x80000007
  | .addressWidth => 0x80000008
  | .svm => 0x8000000A
  | .tlb1GB => 0x80000019
  | .optimizations => 0x8000001A
  | .ibs => 0x8000001B
  | .lwp => 0x8000001C
  | .amdDeterministicCache => 0x8000001D
  | .amdTopology => 0x8000001E
  | .sev => 0x8000001F
  | .amdQos => 0x80000020
  | .amdFeatures2 => 0x80000021
  | .amdPerfmon => 0x80000022
  | .multiKey => 0x80000023
  | .sev2 => 0x80000025
  | .amdTopologyV2 => 0x80000026

def query (id : PageId) (n : UInt32 := 0) : CPUIDQuery := ⟨id.leaf, n⟩

/-- Identifies the function only. Layout lookup also checks ECX. -/
def ofQuery (q : CPUIDQuery) : Option PageId :=
  match q.leaf.toNat with
  | 0x00 => some .maximumBasic
  | 0x01 => some .versionInfo
  | 0x02 => some .legacyCacheDescriptors
  | 0x03 => some .serialNumber
  | 0x04 => some .deterministicCache
  | 0x05 => some .monitor
  | 0x06 => some .thermal
  | 0x07 => some .structuredFeatures
  | 0x09 => some .directCacheAccess
  | 0x0A => some .perfmon
  | 0x0B => some .topology
  | 0x0D => some .xsave
  | 0x0F => some .platformQuality
  | 0x10 => some .allocation
  | 0x12 => some .sgx
  | 0x14 => some .processorTrace
  | 0x15 => some .timing
  | 0x16 => some .processorFrequency
  | 0x17 => some .soc
  | 0x18 => some .deterministicAddressTranslation
  | 0x19 => some .keyLocker
  | 0x1A => some .hybrid
  | 0x1B => some .pconfig
  | 0x1C => some .lbr
  | 0x1D => some .tile
  | 0x1E => some .tmul
  | 0x1F => some .topologyV2
  | 0x20 => some .historyReset
  | 0x21 => some .tdx
  | 0x23 => some .extendedPerfmon
  | 0x24 => some .avx10
  | 0x27 => some .asymmetricMonitoring
  | 0x28 => some .asymmetricAllocation
  | 0x80000000 => some .extendedMaximum
  | 0x80000001 => some .extendedFeatures
  | 0x80000002 => some .brandString0
  | 0x80000003 => some .brandString1
  | 0x80000004 => some .brandString2
  | 0x80000005 => some .amdL1CacheInfo
  | 0x80000006 => some .extendedCacheInfo
  | 0x80000007 => some .powerManagement
  | 0x80000008 => some .addressWidth
  | 0x8000000A => some .svm
  | 0x80000019 => some .tlb1GB
  | 0x8000001A => some .optimizations
  | 0x8000001B => some .ibs
  | 0x8000001C => some .lwp
  | 0x8000001D => some .amdDeterministicCache
  | 0x8000001E => some .amdTopology
  | 0x8000001F => some .sev
  | 0x80000020 => some .amdQos
  | 0x80000021 => some .amdFeatures2
  | 0x80000022 => some .amdPerfmon
  | 0x80000023 => some .multiKey
  | 0x80000025 => some .sev2
  | 0x80000026 => some .amdTopologyV2
  | _ => none

@[simp] theorem ofQuery_query (id : PageId) (n : UInt32) :
    ofQuery (id.query n) = some id := by
  cases id <;> rfl

end PageId
end Silmaril.X86.CPUID.Pages
