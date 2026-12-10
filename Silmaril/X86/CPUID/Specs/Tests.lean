module

public import Silmaril.X86.CPUID.Specs.Thms

@[expose] public section
namespace Silmaril.X86.CPUID.Specs

example : classify 0 = .basic := by decide
example : classify 0x80000000 = .extended := by decide
example : classify 0x40000000 = .hypervisor := by decide
example : classify 0xC0000000 = .exceptional := by decide
example (p : QueryPolicy) (q : CPUIDQuery) :
    QueryPolicy.decide p q = QueryPolicy.decide p q := rfl
example (p : ResultSpec) (q : QuerySpec) :
    (∀ query, possible p query → q query) ↔ SpecImplies p (cylinder q) :=
  possible_cylinder_adjunction p q
example (x : CpuInfoShape) (h : x.l2_cache = none) :
    compatible { x with l2_cache := none } x := absent_l2_compatible x h
example : qemuHaswell.satisfies := qemuHaswell_satisfies

end Silmaril.X86.CPUID.Specs
