module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Example

/-! # Loops that run a bounded number of times

- `cert`, `certOnce`: `loop k1 k2` (two iterations) and `loopOnce k1 k2`
  (one iteration) are natively `k1(k2(x))`, by the LetIter `fixpoint` law,
  case and let beta, and let eta; the residual loop of the last unfolding is
  in the branch that is not taken.
- `twice_once_valid`: the two loops are valid against each other.
- `orders_separate`: loops exiting with the two request orders are not
  valid (through `unfold_validAt_iff` and
  `EffectExample.order_separates_native`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample

open EffectExample (EOp oneAtom)
open LetIter.LocallyNameless (Derivation Equiv)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

theorem cert : Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loop .k1 .k2)
    (.op .k1 (.op .k2 (.bv 0))) (.base ()) :=
  LoopProofs.cert (.inl rfl) (.inr rfl)

theorem certOnce : Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loopOnce .k1 .k2)
    (.op .k1 (.op .k2 (.bv 0))) (.base ()) :=
  LoopProofs.certOnce (.inl rfl) (.inr rfl)

theorem twice_once_valid (d₁ : Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loop .k1 .k2) (.base ()))
    (d₂ : Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loopOnce .k1 .k2) (.base ())) :
    RepairedLocallySmallValidity false d₁ d₂ :=
  LoopProofs.twice_once_valid d₁ d₂

theorem orders_separate (d₁ : Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loop .k1 .k2) (.base ()))
    (d₂ : Derivation EOp (Ctx.nil : Ctx Empty (Ty Unit)) oneAtom (loop .k2 .k1) (.base ())) :
    ¬ RepairedLocallySmallValidity false d₁ d₂ :=
  LoopProofs.orders_separate d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample
