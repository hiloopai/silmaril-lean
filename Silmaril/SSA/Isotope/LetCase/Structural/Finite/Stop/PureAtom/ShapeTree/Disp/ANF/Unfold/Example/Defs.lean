module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Defs

/-! # Loops that run a bounded number of times

LetIter loops over the requests of `EffectExample`, with state
`unit + unit` and one input `x`. The body inspects the state: at `inl ()` it
continues with `inr ()`; at `inr ()` it exits with `f(g(x))`.
- `loop f g` starts at `inl ()` and iterates twice;
- `loopOnce f g` starts at `inr ()` and iterates once.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample

open EffectExample (EOp)

abbrev S : Ty Unit := .coprod .unit .unit

/-- Over `x, s`: the state is `#0`; in the `inr` branch `x` is `#2`. -/
def body (f g : EOp) : LetIter.LocallyNameless.Tm Empty EOp 2 :=
  .case (.bv 0) (.inr (.inr .unit)) (.inl (.op f (.op g (.bv 2))))

def loop (f g : EOp) : LetIter.LocallyNameless.Tm Empty EOp 1 := .iter (.inl .unit) (body f g)
def loopOnce (f g : EOp) : LetIter.LocallyNameless.Tm Empty EOp 1 := .iter (.inr .unit) (body f g)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample
