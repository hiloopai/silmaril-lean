module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Directed.Defs

/-! # No other primitives

`PEmpty` as the base signature, so `DirSig PEmpty S T` has exactly `lo` and `hi`. -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered.Directed.Example

instance : HasTy PEmpty (Ty Empty) := ⟨PEmpty.elim, PEmpty.elim⟩

end Silmaril.Isotope.LetCase.Ordered.Directed.Example
