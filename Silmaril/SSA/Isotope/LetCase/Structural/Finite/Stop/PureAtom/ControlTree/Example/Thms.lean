module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example

/-! # A request between two lookups

The shared tree is `case find(x) of inl a ⇒ r ← relay(a); case find(r) of
inl b ⇒ leaf₁ | …`.
- `keysOK`: `find(r)` is not the outer key `find(x)` weakened across `a` and
  `r`, and `relay` is a request.
- `complete`: `ControlTree.tree_iff` applies for any fills satisfying
  `FillOK`, for instance `sendAt j` (`fillOK`).
- `payload_ne_reply`: sending the payload `b` found from the reply is
  separated from sending the reply `r` itself. The proof uses the admissible
  choice `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
  and cancels the pending `relay(input 5)` at the reply `input 7`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := RelayOp) false := ExampleProofs.pureSum

theorem keysOK : tree.KeysOK false .root := ExampleProofs.keysOK

theorem fillOK (j : Fin 4) (hj : leafCtx.get j = .base ()) : tree.FillOK false .root (sendAt j hj) :=
  ExampleProofs.fillOK j hj

theorem complete (F F' : tree.Fill .unit) (hF : tree.FillOK false .root F)
    (hF' : tree.FillOK false .root F') :
    AbortEquiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit ↔
      ValidAt false (tree.derivation F) (tree.derivation F') :=
  ControlTree.tree_iff pureSum tree F F' keysOK hF hF'

theorem payload_ne_reply :
    ¬ ValidAt false (tree.derivation (sendAt 0 rfl)) (tree.derivation (sendAt 1 rfl)) :=
  ExampleProofs.payload_ne_reply

/-- Hence the two programs are not natively equal either. -/
theorem payload_ne_reply_native :
    ¬ AbortEquiv false Γ₀ oneAtom (tree.term (sendAt 0 rfl)) (tree.term (sendAt 1 rfl)) .unit :=
  fun h => payload_ne_reply ((complete _ _ (fillOK 0 rfl) (fillOK 1 rfl)).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example
