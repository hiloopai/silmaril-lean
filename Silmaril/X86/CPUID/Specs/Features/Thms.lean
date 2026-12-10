module

public import Silmaril.X86.CPUID.Specs.Features.Defs

public section
namespace Silmaril.X86.CPUID.Specs

variable {f : FeatureNeed} {p : QueryPolicy} {c : Oracle} {s : MSRState}

theorem lift_feature : lift (featureResultSpec f) c ↔ f.advertised (c f.coord.query) :=
  ⟨fun h => h _ rfl, fun h q eq => by subst q; exact h⟩

theorem FeatureNeed.present_iff :
    f.present p c ↔ f.coord.supported p c ∧ lift (featureResultSpec f) c := by
  simp [FeatureNeed.present, lift_feature]

instance : MonotoneProvidesSpec Requirements QueryPolicy where
  mono h _ _ ha f hf := ha f (h hf)

theorem visibleRead?_some {v q w} :
    visibleRead? v s p c q = some w ↔ v s q ∧ p.supports c q ∧ c q = w := by
  simp [visibleRead?, QueryPolicy.read?]

theorem clearBitWhen_iff {active k i} :
    clearBitWhen active k i s p c ↔
      (active s → k.supported p c → (k.read c).toNat.testBit i.val = false) := by
  simp [clearBitWhen]

theorem clearWhen_bit {active} (h : clearWhen active f s p c)
    (ha : active s) (hs : f.coord.supported p c) :
    f.advertised (c f.coord.query) = false :=
  clearBitWhen_iff.mp h ha hs

theorem tsxEffect_bits (h : tsxEffect s p c) (ha : tsxCpuidClear s)
    (hs : FeatureWord.leaf7Ebx.coord.supported p c) :
    (c ⟨7, 0⟩).ebx.toNat.testBit 4 = false ∧ (c ⟨7, 0⟩).ebx.toNat.testBit 11 = false :=
  ⟨clearWhen_bit h.1 ha hs, clearWhen_bit h.2 ha hs⟩

variable {effect : MSRState → BundleSpec} {A B : BundleSpec}

theorem possibleBit_mono {k i b} (h : A.implies B) :
    possibleBit A p k i b → possibleBit B p k i b :=
  fun ⟨d, hd, hs, hv⟩ => ⟨d, h d hd, hs, hv⟩

theorem possibleBit_unsupported {k : Coordinate} {i b}
    (h : ∀ d, B d → k.supported p d = false) : ¬ possibleBit B p k i b :=
  fun ⟨d, hd, hs, _⟩ => Bool.noConfusion (hs.symm.trans (h d hd))

theorem possibleBit_present :
    possibleBit B p f.coord f.location.2 true ↔ ∃ d, B d ∧ f.present p d := by
  simp [possibleBit, FeatureNeed.present, FeatureNeed.advertised, Coordinate.read]

theorem clearBitWhen_excludes {active : MSRState → Bool} {k i} (ha : active s) :
    ¬ possibleBit (B.inter (clearBitWhen active k i s p)) p k i true :=
  fun ⟨_, h, hs, hv⟩ => Bool.noConfusion (hv.symm.trans (clearBitWhen_iff.mp h.2 ha hs))

theorem constrain_subset : (constrain effect s B).implies B := fun _ h => h.1

theorem constrain_mono (h : A.implies B) :
    (constrain effect s A).implies (constrain effect s B) :=
  fun d hd => ⟨h d hd.1, hd.2⟩

theorem constrain_inter :
    constrain effect s (A.inter B) = (constrain effect s A).inter (constrain effect s B) := by
  funext d
  exact propext ⟨fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩⟩

theorem constrain_idem : constrain effect s (constrain effect s B) = constrain effect s B := by
  funext d
  exact propext ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

end Silmaril.X86.CPUID.Specs
