module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.PureBind.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.PureBind.Example

/-! # A bound Boolean pure result, passed on and re-tested after effects

- `prog_src`: `let b = isOn(x) in …` is in the fragment by
  `ShapeSrc.pureBind`; `complete` is `src_iff` against any witnessed term.
- `prog_progB`: calling `isOn(x)` again after `ping(x)` and `send(b)` is
  natively testing `b`. The repeated call is the same pinned key: the bound
  value and the later call stay correlated, with no new pure choice.
- `prog_progC`: sending `b` differs from sending `inl ()`: where
  `isOn(input 0) = inr ()`, `send` receives `inr ()` after `ping` is
  cancelled.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PbOp) false := ExampleProofs.pureSum

theorem prog_src : ShapeSrc (false : Bool) oneAtom .unit prog := ExampleProofs.prog_src

theorem complete {u : Tm Empty PbOp 1} (hu : ShapeSrc (false : Bool) oneAtom .unit u)
    (d₁ : Derivation PbOp Γ₀ oneAtom prog .unit) (d₂ : Derivation PbOp Γ₀ oneAtom u .unit) :
    AbortEquiv false Γ₀ oneAtom prog u .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete hu d₁ d₂

theorem prog_progB : Equiv false Γ₀ oneAtom prog progB .unit := ExampleProofs.prog_progB

theorem prog_progC (d₁ : Derivation PbOp Γ₀ oneAtom prog .unit) (d₂ : Derivation PbOp Γ₀ oneAtom progC .unit) :
    ¬ ValidAt false d₁ d₂ :=
  ExampleProofs.prog_progC d₁ d₂

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureBindExample
