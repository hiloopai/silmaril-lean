module

public import Silmaril.X86.CPUID.Specs.Enumeration.Defs
public import Silmaril.X86.CPUID.Specs.Range.Thms
import Silmaril.Proofs.X86.CPUID.Specs.Enumeration.Consistent

public section
namespace Silmaril.X86.CPUID.Specs

variable {p : QueryPolicy} {c : Oracle} {q : CPUIDQuery}

namespace QueryPolicy

theorem enumerated_iff : p.enumerated c q ↔ p.supports c q ∧ p.enumerationGuard c q := by
  simp [enumerated]

theorem enumerated_other (h7 : q.leaf ≠ 7) (hd : q.leaf ≠ 0xd) :
    p.enumerated c q = p.supports c q := by
  simp [enumerated, enumerationGuard, h7, hd]

theorem enumerated_seven (i : UInt32) :
    p.enumerated c ⟨7, i⟩ ↔ p.supports c ⟨7, i⟩ ∧ p.supports c ⟨0, 0⟩ ∧
      p.supports c ⟨7, 0⟩ ∧ i ≤ (c ⟨7, 0⟩).eax := by
  simp [enumerated, enumerationGuard, and_assoc]

theorem enumerated_xsave (i : UInt32) :
    p.enumerated c ⟨0xd, i⟩ ↔ p.supports c ⟨0xd, i⟩ ∧ p.supports c ⟨0, 0⟩ ∧
      p.supports c ⟨1, 0⟩ ∧ (c ⟨1, 0⟩).ecx.toNat.testBit 26 ∧
      (i < 2 ∨ (i ≤ 62 ∧ p.supports c ⟨0xd, 0⟩ ∧ p.supports c ⟨0xd, 1⟩ ∧
        xstateComponent (c ⟨0xd, 0⟩) (c ⟨0xd, 1⟩) i)) := by
  simp [enumerated, enumerationGuard, and_assoc]

/-- Component admission requires successful discovery at both mask records. -/
theorem enumerated_component {i : UInt32} (hi : 2 ≤ i) :
    p.enumerated c ⟨0xd, i⟩ ↔ p.supports c ⟨0xd, i⟩ ∧ i ≤ 62 ∧
      p.enumerated c ⟨0xd, 0⟩ ∧ p.enumerated c ⟨0xd, 1⟩ ∧
      xstateComponent (c ⟨0xd, 0⟩) (c ⟨0xd, 1⟩) i := by
  have hn : ¬ i < 2 := Nat.not_lt.mpr (show 2 ≤ i.toNat from hi)
  simp [enumerated_xsave, hn]
  tauto

theorem checkedRead?_some {w} :
    p.checkedRead? c q = some w ↔ p.enumerated c q ∧ c q = w := by
  simp [checkedRead?]

theorem checkedRead?_refines {w} (h : p.checkedRead? c q = some w) :
    p.read? c q = some w := by
  obtain ⟨hs, hw⟩ := checkedRead?_some.mp h
  simp [read?, (enumerated_iff.mp hs).1, hw]

theorem checkedObserve?_words (d : CPUIDImplementation) (t : TypedQuery) :
    (p.checkedObserve? d t).map TypedResult.words = p.checkedRead? d.result t.raw := by
  unfold checkedObserve?
  cases p.checkedRead? d.result t.raw <;> rfl

end QueryPolicy

theorem EnumerationConsistent.iff_agree :
    EnumerationConsistent p c ↔ ∀ t, p.enumerated c t = p.supports c t := by
  simp [EnumerationConsistent, QueryPolicy.enumerated]

/-- It suffices to check the two leaves with additional discovery rules. -/
theorem EnumerationConsistent.of_leaves
    (h7 : ∀ i, p.supports c ⟨7, i⟩ → p.enumerationGuard c ⟨7, i⟩)
    (hd : ∀ i, p.supports c ⟨0xd, i⟩ → p.enumerationGuard c ⟨0xd, i⟩) :
    EnumerationConsistent p c :=
  Silmaril.Proofs.X86.CPUID.Specs.consistent_of_leaves h7 hd

theorem EnumerationConsistent.read_eq (h : EnumerationConsistent p c) :
    p.checkedRead? c q = p.read? c q := by
  rw [QueryPolicy.checkedRead?, EnumerationConsistent.iff_agree.mp h, QueryPolicy.read?]

/-- Without consistency, Lawful only constrains fallback on policy rejection. -/
theorem Lawful.fallback_of_not_enumerated {m f} (h : Lawful p m f c)
    (hc : EnumerationConsistent p c) (hn : p.enumerated c q = false) :
    (f q).holds c q :=
  h.fallback_of_unsupported ((EnumerationConsistent.iff_agree.mp hc q).symm.trans hn)

end Silmaril.X86.CPUID.Specs
