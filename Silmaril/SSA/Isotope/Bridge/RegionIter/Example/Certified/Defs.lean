module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Example.Defs

/-! # The direct exit compared with the nested regression -/

@[expose] public section

namespace Silmaril.Isotope.Morphism.SSAIter.Example

/-- Exit `0` with `()` at once, with no CFG. -/
def direct (Φ : Type) : LambdaSSA.Region Φ := .br 0 .unit

end Silmaril.Isotope.Morphism.SSAIter.Example
