module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example

/-! # Two lookups with atom payloads

`find : atom → atom + unit` is declared pure and `send` is a request, over
two input atoms `x` and `y`.

- Distinct keys (`find x`, then `find y`):
  - `complete`: any product-calling bodies after the two bindings are
    valid-equal exactly when natively equal. When `x` and `y` are the same
    atom the two queries alias, so they are not assumed distinct at every
    input.
  - `order_ne`: sending the two found payloads in either order is separated.
  - `distinct_ne`: sending the payload of `find x` is separated from sending
    that of `find y`.
  - `swap_equiv`: the two lookups commute natively.
- Shared key (`find x` twice): `shared_equiv` shows that using the first
  answer or the second is natively equal, hence valid (`shared_valid`).
  Every admissible model answers both bindings alike.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PayOp) false := ExampleProofs.pureSum

theorem complete {D : Ty Unit} {body body' : Tm Empty PayOp 4}
    (d : Derivation PayOp Γ₀ answers body D) (d' : Derivation PayOp Γ₀ answers body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct body) (bindQueries distinct body') D ↔
      ValidAt false (bindDerivation distinct d) (bindDerivation distinct d') :=
  queries_iff pureSum distinct ExampleProofs.distinct_pure ExampleProofs.distinct_not_prod
    ExampleProofs.distinct_injective d d' hb hb'

theorem order_ne :
    ¬ ValidAt false (bindDerivation distinct sendABDerivation)
      (bindDerivation distinct sendBADerivation) :=
  ExampleProofs.order_ne

theorem distinct_ne :
    ¬ ValidAt false (bindDerivation distinct (sendAnswerDerivation 1 rfl))
      (bindDerivation distinct (sendAnswerDerivation 0 rfl)) :=
  ExampleProofs.distinct_ne

theorem shared_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries shared (sendAnswer 1))
      (bindQueries shared (sendAnswer 0)) .unit :=
  ExampleProofs.shared_equiv

theorem shared_valid :
    ValidAt false (bindDerivation shared (sendAnswerDerivation 1 rfl))
      (bindDerivation shared (sendAnswerDerivation 0 rfl)) :=
  Stop.Pure.validAt_of_abortEquiv _ _ shared_equiv

theorem swap_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct sendAB)
      (bindQueries swapped (sendAB.rename (swapTwo 2))) .unit :=
  ExampleProofs.swap_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example
