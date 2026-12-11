module

public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter

public section
namespace Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs

theorem governed {t : Surface.Target} (p : Standard.Prepared t) {s l x ascii ty}
    (scope : s.path = ["Basic_classes"]) :
    Basic.Governed ((Lists.Unfoldr.rules t).union p.rules rfl) s ⟨l, .spec x ascii ty⟩ Basic.structuralSite := by
  rintro w v ((h | h) | ⟨cs,h | h⟩)
  · cases h.2.1
  · exact p.governsStructural scope w v (.inl h)
  · cases h
  · exact p.governsStructural scope w v (.inr ⟨cs,h⟩)

end Silmaril.Logic.Lem.Library.Strings.Emitted.Proofs
