module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example

/-! # A declared-pure query asked twice

`test : atom → unit + unit` is declared pure.
- Asking `test a` again inside its own left branch is natively redundant
  (`twice_equiv`). The two runs agree in every oracle model
  (`twice_consistent`): a repeated query gets the same answer.
- A single oracle is not faithful: the `left` oracle runs the query like its
  left branch (`once_left`), and the `right` oracle like its right branch
  (`once_right`). The family separates the query from each branch alone
  (`once_ne_send`, `once_ne_halt`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example

open LocallyNameless (Equiv)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := QueryOp) false :=
  ExampleProofs.pureSum

theorem twice_equiv : Equiv false Γ₀ oneAtom twice once .unit :=
  ExampleProofs.twice_equiv

theorem twice_consistent (o : Oracle QueryOp) (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false o twiceDerivation ρ = orun false o onceDerivation ρ :=
  ExampleProofs.twice_consistent o ρ

theorem once_left (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false (fun _ _ => true) onceDerivation ρ = pending QueryOp.send (ρ 0) :=
  ExampleProofs.once_left ρ

theorem once_right (ρ : BoundEnv (CVal Unit QueryOp) oneAtom) :
    orun false (fun _ _ => false) onceDerivation ρ = pending QueryOp.halt unitArg :=
  ExampleProofs.once_right ρ

theorem once_ne_send : ¬ ValidAt false onceDerivation sendDerivation :=
  ExampleProofs.once_ne_send

theorem once_ne_halt : ¬ ValidAt false onceDerivation haltDerivation :=
  ExampleProofs.once_ne_halt

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Example
