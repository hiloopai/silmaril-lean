module

public import Silmaril.Semantics.Brookes.Divergence.Composition.Defs
public import Silmaril.SSA.Isotope.BrookesLetParIter.Divergence.Defs

/-! # Multi-step evaluation of typed SC iteration -/

@[expose] public section

namespace Silmaril.Isotope.BrookesLetParIter.Divergence

open Silmaril.Semantics.Brookes.Divergence

/-- Run the seed and the type-indexed body at their supplied entries. The
body result uses the SC interpretation of `coprod B A`. -/
def evalIterMachines {A B : SCType} {X : Type} {Y : value A → Type}
    (seed : Machine Store X (value A))
    (body : (a : value A) → Machine Store (Y a) (value (coprod B A)))
    (entry : (a : value A) → Y a) : Machine Store (X ⊕ Sigma Y) (value B) :=
  seed.iterateMachines body entry

end Silmaril.Isotope.BrookesLetParIter.Divergence
