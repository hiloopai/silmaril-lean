module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example

/-! # Repeating a lookup at an internal node

The shared tree is `case find(x) of inl a ⇒ case find(x) of inl a' ⇒ case
find(a') of …`. The inner `find(x)` repeats the outer key, so its right
branch `leaf₃` is unreachable. The deeper key `find(a')` uses the repeated
payload.
- `not_keysOK`: `tree_iff` and `tree_repeats_iff` do not apply.
- `complete`: `tree_prune_iff` does, for any fills satisfying `LeafOK`.
- `dead_irrelevant`: sending `x` or doing nothing at `leaf₃` gives natively
  equal programs, and hence valid-equal ones (`dead_valid`).
- `payload_reused`: sending `a'` at `leaf₁` is natively sending `a`.

Both native equalities are proved under the outer case. There, the inner
scrutinee reads `inl a` (`case_known` through the hole form), and case beta
selects the known branch.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open AdaptiveAlias.Example
open SumTree.Example
open TreeRepeat.Example (leafCtx)

theorem nodesPure : tree.NodesPure false := ExampleProofs.nodesPure

theorem not_keysOK : ¬ tree.KeysOK false .root := ExampleProofs.not_keysOK

theorem leafOK (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ())
    (dead : LeafFill FindOp (innerCtx.snoc .unit) .unit)
    (hd : (∀ i, IsPure false (dead.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) (dead.q i).op)) ∧
      ProdCalls (α := Unit) false dead.body) : tree.LeafOK false (fill j hj dead) :=
  ExampleProofs.leafOK j hj dead hd

theorem complete (F F' : tree.Fill .unit) (hF : tree.LeafOK false F)
    (hF' : tree.LeafOK false F') :
    AbortEquiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit ↔
      ValidAt false (tree.derivation F) (tree.derivation F') :=
  SumTree.tree_prune_iff SumTree.Example.pureSum tree F F' nodesPure hF hF'

theorem dead_irrelevant (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ()) :
    Equiv false Γ₀ oneAtom (tree.term (fill j hj deadSend)) (tree.term (fill j hj deadUnit))
      .unit :=
  ExampleProofs.dead_irrelevant j hj

theorem dead_valid (j : Fin 4) (hj : (leafCtx.snoc (.base ())).get j = .base ()) :
    ValidAt false (tree.derivation (fill j hj deadSend)) (tree.derivation (fill j hj deadUnit)) :=
  validAt_of_abortEquiv _ _ (.equiv (dead_irrelevant j hj))

theorem payload_reused (dead : LeafFill FindOp (innerCtx.snoc .unit) .unit) :
    Equiv false Γ₀ oneAtom (tree.term (fill 1 rfl dead)) (tree.term (fill 2 rfl dead)) .unit :=
  ExampleProofs.payload_reused dead

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune.Example
