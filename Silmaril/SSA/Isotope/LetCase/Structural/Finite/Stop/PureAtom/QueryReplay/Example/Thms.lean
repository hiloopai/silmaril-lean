module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example

/-! # Lookups bound in different orders, repeated, or unused

The signature is that of `MultiQuery.Example`: `find : atom → atom + unit` is
pure and `send` is a request.

- `complete`: a program binding `find x, find y` and one binding
  `find y, find x, find x` are valid-equal exactly when natively equal, for
  any product-calling bodies. The two non-Boolean keys appear in different
  orders, and one key is repeated.
- `replay_AB`: sending both payloads in order after `find x, find y` replays
  natively to `yxx`. It reads the second copy of `find x`, so the first copy
  is unused.
- `hetero_order_ne`: across the two lists, the in-order and reversed sends
  remain separated.
- `unused_equiv`: an extra, unused binding of `find y` is removed natively.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open MultiQuery.Example

theorem complete {D : Ty Unit} {body : Tm Empty PayOp 4} {body' : Tm Empty PayOp 5}
    (d : Derivation PayOp Γ₀ answers body D) (d' : Derivation PayOp Γ₀ yxxAnswers body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct body) (bindQueries yxx body') D ↔
      ValidAt false (bindDerivation distinct d) (bindDerivation yxx d') :=
  lists_iff MultiQuery.Example.pureSum distinct yxx ExampleProofs.distinct_pure
    ExampleProofs.distinct_not_prod ExampleProofs.yxx_pure ExampleProofs.yxx_not_prod d d' hb hb'

theorem replay_AB :
    AbortEquiv false Γ₀ twoAtoms (bindQueries distinct sendAB) (bindQueries yxx sendAB') .unit :=
  ExampleProofs.replay_AB

theorem hetero_order_ne :
    ¬ ValidAt false (bindDerivation distinct sendABDerivation) (bindDerivation yxx sendBA'Derivation) :=
  ExampleProofs.hetero_order_ne

theorem hetero_valid :
    ValidAt false (bindDerivation distinct sendABDerivation) (bindDerivation yxx sendAB'Derivation) :=
  Stop.Pure.validAt_of_abortEquiv _ _ replay_AB

theorem unused_equiv :
    AbortEquiv false Γ₀ twoAtoms (bindQueries onlyX sendNewest) (bindQueries swapped sendNewest₂)
      .unit :=
  ExampleProofs.unused_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Example
