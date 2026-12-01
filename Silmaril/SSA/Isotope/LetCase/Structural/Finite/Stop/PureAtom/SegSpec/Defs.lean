module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Defs

/-! # Programs with one request and any later tests

`oneKit K0 pe` has leaves that either return, or issue one request followed
by a fixed segment of any pure tests, ending in residuals of the terminal
kit `K0`. The later keys may repeat earlier keys, mention earlier slots
only, or neither: there is no freshness condition.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- A return, or one request followed by any pure tests and `K0` residuals. -/
noncomputable abbrev oneKit (K0 : LeafKit Φ C) (pe : ε) : LeafKit Φ C :=
  orKit (retKit pe) (stepKit pe (fun _ => True) K0)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
