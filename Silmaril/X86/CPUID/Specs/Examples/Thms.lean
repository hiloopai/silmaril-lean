module

public import Silmaril.X86.CPUID.Specs.Examples.Defs
public import Silmaril.X86.CPUID.Specs.Thms

public section
namespace Silmaril.X86.CPUID.Specs.Examples

theorem lawful (b : Bool) : Lawful policy maxima (fun _ => .zero) (cpu b).result := by
  apply QueryPolicy.complete_lawful <;> first | rfl | exact fun _ => rfl

theorem v1_admitted : (haswellV1.satisfies policy).models (cpu false) := by rfl

theorem v2_admitted : (haswellV2.satisfies policy).models (cpu true) := by rfl

theorem v2_rejected_by_v1 : ¬ (haswellV1.satisfies policy).models (cpu true) := by
  change false ≠ true
  decide

theorem sse_present : FeatureNeed.sse.present policy (cpu true).result := by rfl

theorem sse_lifted : (lift (featureResultSpec .sse)).models (cpu true) :=
  (FeatureNeed.present_iff.mp sse_present).2

theorem rtm_missing : FeatureNeed.rtm.present policy (cpu true).result = false := by rfl

theorem indicated : (info.indicated extraction).models (cpu true) := by rfl

theorem l2_wildcard :
    (CpuInfo.compatible { info with l2_cache := none } extraction).models (cpu true) ∧
      ¬ (CpuInfo.indicated { info with l2_cache := none } extraction).models (cpu true) :=
  CpuInfo.known_l2 indicated (by decide)

/-- The two profiles agree on one observation but share no bundle. -/
theorem vendor_in_both_projections :
    ((project (haswellV1.satisfies policy)).inter (project (haswellV2.satisfies policy)))
      ⟨0, 0⟩ (Leaf0.toWords ⟨0xd, .genuineIntel⟩) :=
  ⟨⟨_, v1_admitted, rfl⟩, ⟨_, v2_admitted, rfl⟩⟩

theorem no_joint_projection (q : CPUIDQuery) (w : CPUIDWords) :
    ¬ project ((haswellV1.satisfies policy).inter (haswellV2.satisfies policy)) q w :=
  fun ⟨_, h, _⟩ => haswellV1_incompatible_clear (s := msrs 2) rfl h.1
    (haswellV2_tsxEffect _ h.2)

end Silmaril.X86.CPUID.Specs.Examples
