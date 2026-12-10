module

public import Silmaril.X86.CPUID.Specs.CpuInfo.Defs
import Silmaril.Proofs.X86.CPUID.Specs.CpuInfo.Decode

public section
namespace Silmaril.X86.CPUID.Specs

variable {x y z : CpuInfo} {e : Extraction} {c : Oracle} {P Q : CpuInfo → Prop}

theorem CpuInfo.refines_self (x : CpuInfo) : x ≤ x := ⟨rfl, fun _ _ => rfl⟩

theorem CpuInfo.refines_trans (h : x ≤ y) (g : y ≤ z) : x ≤ z :=
  ⟨h.1.trans g.1, fun k hk =>
    (h.2 k (fun he => hk ((g.2 k hk).symm.trans he))).trans (g.2 k hk)⟩

theorem Extraction.matching_mono (h : ∀ a, P a → Q a) :
    (e.matching P).implies (e.matching Q) :=
  fun _ ⟨a, ha, hp⟩ => ⟨a, ha, h a hp⟩

theorem Extraction.matching_inter :
    e.matching (fun a => P a ∧ Q a) = (e.matching P).inter (e.matching Q) := by
  funext c
  cases he : e.run c <;> simp [Extraction.matching, BundleSpec.inter, he]

instance : MonotoneProvidesSpec CpuInfo Extraction where
  mono h _ := Extraction.matching_mono (fun _ g => CpuInfo.refines_trans g h)

theorem CpuInfo.indicated_subset_compatible :
    (x.indicated e).implies (x.compatible e) := fun _ h => ⟨x, h, x.refines_self⟩

theorem CpuInfo.refines_omit_l2 (x : CpuInfo) : x ≤ { x with l2_cache := none } := by
  refine ⟨rfl, ?_⟩
  intro k
  cases k <;> simp [CpuInfo.cache]

theorem CpuInfo.compatible_omit_l2 :
    (x.compatible e).implies (CpuInfo.compatible { x with l2_cache := none } e) :=
  MonotoneProvidesSpec.mono x.refines_omit_l2 e

theorem CpuInfo.indicated_unique (h : x.indicated e c) (g : y.indicated e c) : x = y :=
  Option.some.inj (h.symm.trans g)

theorem CpuInfo.known_l2 (h : x.indicated e c) (hk : x.l2_cache ≠ none) :
    CpuInfo.compatible { x with l2_cache := none } e c ∧
      ¬ CpuInfo.indicated { x with l2_cache := none } e c :=
  ⟨⟨x, h, x.refines_omit_l2⟩, fun g => hk (congrArg CpuInfo.l2_cache (indicated_unique h g))⟩

namespace Decode

/-- Successful extraction under the supplied decoder requires support for
every non-cache query it uses. -/
theorem cpuInfo_supported {fuel p platform} (h : cpuInfo? fuel p platform c = some x) :
    p.supports c ⟨0, 0⟩ ∧ p.supports c ⟨0x80000002, 0⟩ ∧ p.supports c ⟨0x80000003, 0⟩ ∧
      p.supports c ⟨0x80000004, 0⟩ ∧ p.supports c ⟨0xb, 0⟩ ∧ p.supports c ⟨0xb, 1⟩ :=
  Silmaril.Proofs.X86.CPUID.Specs.cpuInfo_supported h

/-- Each enumerated size comes from one admitted leaf 4 subleaf, within
the requested bounds and before any index wrap. -/
theorem scan_entry {p i fuel xs k n}
    (h : scanCaches p c i fuel = some xs) (hm : (k, n) ∈ xs) :
    ∃ j, i ≤ j ∧ j < i + fuel ∧ j < 2^32 ∧
      ∃ w, p.read? c ⟨4, UInt32.ofNat j⟩ = some w ∧ slot? w = some k ∧ cacheKiB? w = some n :=
  Silmaril.Proofs.X86.CPUID.Specs.scan_entry h hm

theorem cacheKiB?_iff {w : CPUIDWords} {n : Int32} :
    cacheKiB? w = some n ↔
      cacheBytes w % 1024 = 0 ∧ cacheBytes w / 1024 < 2^31 ∧ Int32.ofNat (cacheBytes w / 1024) = n := by
  simp [cacheKiB?, and_assoc]

end Decode
end Silmaril.X86.CPUID.Specs
