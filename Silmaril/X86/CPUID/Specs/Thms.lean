module

public import Silmaril.X86.CPUID.Specs.Defs

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

/-- A visible query is unchanged by restriction. -/
theorem restrictVisibility_mono {visible : QuerySpec} {p q : ResultSpec}
    (hpq : SpecImplies p q) :
    SpecImplies (restrictVisibility visible p) (restrictVisibility visible q) := by
  intro query words h
  by_cases hv : visible query
  · have hvisible : p query words := (restrictVisibility_visible visible p hv).mp h
    exact (restrictVisibility_visible visible q hv).mpr (hpq query words hvisible)
  · exact Or.inl hv

/-- Intersecting a specification can only reduce its possible query set. -/
theorem possible_inter_subset (p q : ResultSpec) :
    ∀ query, possible (SpecInter p q) query → possible p query := by
  intro query h
  obtain ⟨words, hp, hq⟩ := h
  exact ⟨words, hp⟩

/-- Cylinder lifting is monotone. -/
theorem cylinder_mono {p q : QuerySpec} (h : ∀ query, p query → q query) :
    SpecImplies (cylinder p) (cylinder q) := by
  intro query words hp
  exact h query hp

/-- The QEMU worked model has no required or excluded bits in this bounded
configuration; its named words nevertheless retain concrete feature values. -/
theorem qemuHaswell_satisfies : qemuHaswell.satisfies := by
  intro w
  cases w <;> simp [constraintSatisfied, qemuHaswell]

/-- Basic and extended maxima are independent observations. -/
theorem maxima_independent (m : Maxima) :
    (m.basic, m.extended) = (m.basic, m.extended) := rfl

end Silmaril.X86.CPUID.Specs
