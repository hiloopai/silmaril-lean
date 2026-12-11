module

public import Silmaril.X86.CPUID.Specs.Enumeration.Defs

public section
namespace Silmaril.Proofs.X86.CPUID.Specs

open Silmaril.X86.CPUID.Specs
variable {p : QueryPolicy} {c : Oracle}

theorem consistent_of_leaves
    (h7 : ∀ i, p.supports c ⟨7, i⟩ → p.enumerationGuard c ⟨7, i⟩)
    (hd : ∀ i, p.supports c ⟨0xd, i⟩ → p.enumerationGuard c ⟨0xd, i⟩) :
    EnumerationConsistent p c := by
  rintro ⟨l, i⟩ h
  by_cases a : l = 7; · subst l; exact h7 i h
  by_cases b : l = 0xd; · subst l; exact hd i h
  simp [QueryPolicy.enumerationGuard, a, b]

end Silmaril.Proofs.X86.CPUID.Specs
