module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.SumArg.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.SumArg

/-! # Sum-valued pure calls nested in arguments and keys

A sum-valued pure call is never a symbolic value nor an effect: nested in an
argument or a test key, it is lifted to a `let` (`DispSrc.unbeta`, by
`letBeta`) and inspected at every shape of its result (`DispSrc.pureBind`).
The witness of the bound form is given at each shape opening by hand; the
lifting itself is a single generic step.
- `sendNested_src`: `send(s(x))`; `caseNested_src`: `case test2(s(x)) of …`.
- `sendBound_nested`: `let q = s(x) in send(q)` is natively `send(s(x))`.
- `complete`: the two nested programs are repaired-equivalent exactly when
  valid.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample

open LocallyNameless (AbortEquiv Derivation Equiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := AOp) false := ExampleProofs.pureSum

theorem sendBound_src : DispSrc (false : Bool) oneAtom .unit sendBound := ExampleProofs.sendBound_src
theorem sendNested_src : DispSrc (false : Bool) oneAtom .unit sendNested := ExampleProofs.sendNested_src
theorem caseNested_src : DispSrc (false : Bool) oneAtom .unit caseNested := ExampleProofs.caseNested_src

theorem sendBound_nested : Equiv (false : Bool) Γ₀ oneAtom sendBound sendNested .unit :=
  ExampleProofs.sendBound_nested

theorem complete (d₁ : Derivation AOp Γ₀ oneAtom sendNested .unit)
    (d₂ : Derivation AOp Γ₀ oneAtom caseNested .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom sendNested caseNested .unit ↔ ValidAt false d₁ d₂ :=
  DispSrc.dispSrc_iff pureSum d₁ d₂ sendNested_src caseNested_src

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumArgExample
