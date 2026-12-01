module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example

/-! # Repeating both ancestor lookups in a leaf

The shared tree is `case find(x) of inl a ⇒ case find(a) of inl b ⇒ …`. At
`leaf₁` the list is `u ← find(x); v ← find(b); w ← find(a)`: a repeat of
the outer key, a new key on the inner payload, and a repeat of the inner key.
- `not_fillOK`: `tree_iff` does not apply to such fills.
- `complete`: `tree_repeats_iff` does, for any fills satisfying `LeafOK`.
- `outer_reused`: sending the left payload of `u` is natively sending `a`.
- `inner_reused`: sending the left payload of `w` is natively sending `b`.
- `inner_ne_outer`: the two programs are not valid-equal. The two reused
  answers stay distinguishable.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open AdaptiveAlias.Example
open SumTree.Example

theorem leafOK (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) :
    tree.LeafOK false (mixedAt j hj) :=
  ExampleProofs.leafOK j hj

theorem not_fillOK (j : Fin 6) (hj : (answerCtx leafCtx mixed).get j = ansTy) :
    ¬ tree.FillOK false .root (mixedAt j hj) :=
  ExampleProofs.not_fillOK j hj

theorem complete (F F' : tree.Fill .unit) (hF : tree.LeafOK false F)
    (hF' : tree.LeafOK false F') :
    AbortEquiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit ↔
      ValidAt false (tree.derivation F) (tree.derivation F') :=
  SumTree.tree_repeats_iff SumTree.Example.pureSum tree F F' SumTree.Example.keysOK hF hF'

theorem outer_reused :
    Equiv false Γ₀ oneAtom (tree.term repeatOuter) (tree.term (sendAt 1 rfl)) .unit :=
  ExampleProofs.outer_reused

theorem inner_reused :
    Equiv false Γ₀ oneAtom (tree.term repeatInner) (tree.term (sendAt 0 rfl)) .unit :=
  ExampleProofs.inner_reused

theorem inner_ne_outer :
    ¬ ValidAt false (tree.derivation repeatInner) (tree.derivation repeatOuter) :=
  ExampleProofs.inner_ne_outer

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat.Example
