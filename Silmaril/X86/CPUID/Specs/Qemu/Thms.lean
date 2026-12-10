module

public import Silmaril.X86.CPUID.Specs.Qemu.Defs
import Silmaril.Proofs.X86.CPUID.Specs.Qemu.Masks

public section
namespace Silmaril.X86.CPUID.Specs

variable {p : QueryPolicy} {c : Oracle}

theorem WordConstraint.accepts_iff (k : WordConstraint) :
    k.accepts p c ↔ k.word.coord.supported p c ∧
      k.word.coord.read c &&& k.required = k.required ∧
      k.word.coord.read c &&& k.excluded = 0 := by
  simp [WordConstraint.accepts, and_assoc]

theorem CpuProfile.words_hold {a : CpuProfile} (h : a.accepts p c) :
    ∀ k ∈ a.words, k.accepts p c := by
  simp only [CpuProfile.accepts, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

theorem QemuCpuConfig.satisfies_iff (x : QemuCpuConfig) :
    x.satisfies p c ↔ ∃ a ∈ x.alternatives, a.accepts p c :=
  List.any_eq_true

instance : MonotoneProvidesSpec QemuCpuConfig QueryPolicy where
  mono h _ _ hx := by
    obtain ⟨a, ha, hc⟩ := (QemuCpuConfig.satisfies_iff _).mp hx
    exact (QemuCpuConfig.satisfies_iff _).mpr ⟨a, h ha, hc⟩

theorem haswellV2_refines : haswellV2 ≤ haswellEither :=
  fun _ h => List.mem_cons_of_mem _ h

theorem QemuCpuConfig.singleton (a : CpuProfile) :
    QemuCpuConfig.satisfies ⟨[a]⟩ p c ↔ a.accepts p c := by
  simp [QemuCpuConfig.satisfies, QemuCpuConfig.accepts]

variable {k : WordConstraint} {f : FeatureNeed}

theorem WordConstraint.required_feature (h : k.accepts p c) (hw : k.word = f.location.1)
    (hb : k.required.toNat.testBit f.location.2.val) : f.present p c :=
  Silmaril.Proofs.X86.CPUID.Specs.required_feature h hw hb

theorem WordConstraint.excluded_feature (h : k.accepts p c) (hw : k.word = f.location.1)
    (hb : k.excluded.toNat.testBit f.location.2.val) : f.present p c = false :=
  Silmaril.Proofs.X86.CPUID.Specs.excluded_feature h hw hb

theorem haswellV1_rtm (h : haswellV1.satisfies p c) : FeatureNeed.rtm.present p c := by
  have hw := CpuProfile.words_hold ((QemuCpuConfig.singleton _).mp h) ⟨.leaf7Ebx, 0x830, 0⟩ (by decide)
  exact WordConstraint.required_feature hw rfl (by decide)

theorem haswellV1_incompatible_clear {s : MSRState} (ha : tsxCpuidClear s)
    (h : haswellV1.satisfies p c) : ¬ tsxEffect s p c :=
  fun g => Bool.noConfusion ((haswellV1_rtm h).symm.trans (g.2 ha))

theorem haswellV2_tsxEffect (s : MSRState) (h : haswellV2.satisfies p c) : tsxEffect s p c := by
  have hw := CpuProfile.words_hold ((QemuCpuConfig.singleton _).mp h) ⟨.leaf7Ebx, 0x20, 0x810⟩ (by decide)
  exact ⟨fun _ => WordConstraint.excluded_feature hw rfl (by decide),
         fun _ => WordConstraint.excluded_feature hw rfl (by decide)⟩

theorem haswellEither_iff :
    haswellEither.satisfies p c ↔ haswellV1.satisfies p c ∨ haswellV2.satisfies p c := by
  simp [haswellEither, haswellV1, haswellV2, QemuCpuConfig.satisfies, QemuCpuConfig.accepts]

/-- Imposing an active clear gate selects exactly the noTSX alternative. -/
theorem haswellEither_clear {s : MSRState} (ha : tsxCpuidClear s) :
    constrain (fun t => tsxEffect t p) s (haswellEither.satisfies p) = haswellV2.satisfies p := by
  funext d
  exact propext ⟨fun h => (haswellEither_iff.mp h.1).resolve_left (fun g => haswellV1_incompatible_clear ha g h.2),
    fun h => ⟨haswellEither_iff.mpr (.inr h), haswellV2_tsxEffect s h⟩⟩

end Silmaril.X86.CPUID.Specs
