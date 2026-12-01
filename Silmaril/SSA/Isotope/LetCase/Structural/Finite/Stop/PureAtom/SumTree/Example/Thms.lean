module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example

/-! # Two nested lookups with the same operator

The shared tree is `case find(x) of inl a ⇒ case find(a) of inl b ⇒ … `.
- `pureSum`, `keysOK`: the operators and node keys satisfy the hypotheses.
- `complete`: `tree_iff` for this tree, with any leaf fills satisfying
  `FillOK`. The inner key `find(a)` differs from the weakened outer key
  `find(x)`, although the two alias at inputs where `a = x`.
- `inner_ne_outer`: sending the inner payload `b` is separated from sending
  the outer payload `a`. The proof uses the admissible choice
  `find(input 0) = inl (input 5)`, `find(input 5) = inl (input 6)` for the
  whole run.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open AdaptiveAlias.Example

theorem pureSum : PureSum (α := Unit) (Φ := FindOp) false := ExampleProofs.pureSum

/-- The inner key differs from the weakened outer key. -/
theorem keysOK : tree.KeysOK false .root := ExampleProofs.keysOK

theorem complete (F F' : tree.Fill .unit) (hF : tree.FillOK false .root F)
    (hF' : tree.FillOK false .root F') :
    AbortEquiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit ↔
      ValidAt false (tree.derivation F) (tree.derivation F') :=
  tree_iff ExampleProofs.pureSum tree F F' ExampleProofs.keysOK hF hF'

theorem fillOK (j : Fin 3) (hj : (innerCtx.snoc (.base ())).get j = .base ()) :
    tree.FillOK false .root (sendAt j hj) :=
  ExampleProofs.fillOK j hj

theorem inner_ne_outer :
    ¬ ValidAt false (tree.derivation (sendAt 0 rfl)) (tree.derivation (sendAt 1 rfl)) :=
  ExampleProofs.inner_ne_outer

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example
