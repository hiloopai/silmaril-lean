module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example

/-! # Repeating a lookup after a request

The shared tree is `case find(x) of inl a ⇒ r ← relay(a); case find(x) of
inl a' ⇒ case find(r) of …`. The second `find(x)` repeats the outer key
across the request; its `inr` branch `leaf₃` is unreachable.
- `not_keysOK`: `ControlTree.tree_iff` does not apply directly.
- `complete`: `ControlTree.tree_prune_iff` does, for any `LeafOK` fills.
- `dead_irrelevant`, `dead_valid`: sending the reply or doing nothing at
  `leaf₃` gives natively, hence validly, equal programs.
- `payload_reused`: sending `a'` is natively sending `a`, across the request.
- `found_ne_reply`: sending `b`, found from the reply, is separated from
  sending the reply `r`. The repeated lookup is answered by the same model
  as the outer one, and the request is cancelled at the reply `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ControlTree.Example (RelayOp oneAtom replyCtx)

theorem opsOK : tree.OpsOK false := ExampleProofs.opsOK

theorem not_keysOK : ¬ tree.KeysOK false .root := ExampleProofs.not_keysOK

theorem leafOK (j : Fin 5) (hj : leafCtx.get j = .base ())
    (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit)
    (hd : (∀ i, IsPure false (dead.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) (dead.q i).op)) ∧
      ProdCalls (α := Unit) false dead.body) : tree.LeafOK false (fill j hj dead) :=
  ExampleProofs.leafOK j hj dead hd

theorem complete (F F' : tree.Fill .unit) (hF : tree.LeafOK false F)
    (hF' : tree.LeafOK false F') :
    AbortEquiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit ↔
      ValidAt false (tree.derivation F) (tree.derivation F') :=
  ControlTree.tree_prune_iff ControlTree.Example.pureSum tree F F' opsOK hF hF'

theorem dead_irrelevant (j : Fin 5) (hj : leafCtx.get j = .base ()) :
    Equiv false Γ₀ oneAtom (tree.term (fill j hj deadSend)) (tree.term (fill j hj deadUnit))
      .unit :=
  ExampleProofs.dead_irrelevant j hj

theorem dead_valid (j : Fin 5) (hj : leafCtx.get j = .base ()) :
    ValidAt false (tree.derivation (fill j hj deadSend)) (tree.derivation (fill j hj deadUnit)) :=
  validAt_of_abortEquiv _ _ (.equiv (dead_irrelevant j hj))

theorem payload_reused (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit) :
    Equiv false Γ₀ oneAtom (tree.term (fill 1 rfl dead)) (tree.term (fill 3 rfl dead)) .unit :=
  ExampleProofs.payload_reused dead

theorem found_ne_reply :
    ¬ ValidAt false (tree.derivation (fill 0 rfl deadUnit)) (tree.derivation (fill 2 rfl deadUnit)) :=
  ExampleProofs.found_ne_reply

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example
