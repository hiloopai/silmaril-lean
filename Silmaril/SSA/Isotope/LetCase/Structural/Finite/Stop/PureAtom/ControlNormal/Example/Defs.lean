module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.Defs

/-! # Repeating a lookup after a request

Over one input atom `x`, with `find` pure and `relay`, `send` requests, the
shared tree is

```
case find(x) of
| inl a ⇒ r ← relay(a);
    case find(x) of
    | inl a' ⇒ case find(r) of
        | inl b ⇒ leaf₁
        | inr _ ⇒ leaf₂
    | inr _ ⇒ leaf₃
| inr _ ⇒ leaf₄
```

The second `find(x)` repeats the outer key across the request, so `leaf₃` is
unreachable. Below it, the key `find(r)` uses the reply. At `leaf₁`, slot
`0` is `b`, `1` is `a'`, `2` is `r`, `3` is `a` and `4` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open ControlTree.Example (RelayOp oneAtom payloadCtx replyCtx find_trg plain sendDerivation)

abbrev repeatCtx : BoundCtx (Ty Unit) 4 := replyCtx.snoc (.base ())
abbrev leafCtx : BoundCtx (Ty Unit) 5 := repeatCtx.snoc (.base ())

/-- `case find(r) of …`, keyed on the reply. -/
def deep : ControlTree RelayOp repeatCtx := .node .find (.var 1 () rfl) find_trg .leaf .leaf

/-- `case find(x) of …`, repeating the outer key across the request. -/
def repeated : ControlTree RelayOp replyCtx := .node .find (.var 2 () rfl) find_trg deep .leaf

/-- `r ← relay(a); …`. -/
def onPayload : ControlTree RelayOp payloadCtx := .req .relay (.var 0 () rfl) repeated

/-- The shared tree. -/
def tree : ControlTree RelayOp oneAtom := .node .find (.var 0 () rfl) find_trg onPayload .leaf

/-- `leaf₁` sends slot `j`; `leaf₃` is `dead`; the other leaves do nothing. -/
def fill (j : Fin 5) (hj : leafCtx.get j = .base ())
    (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit) : tree.Fill .unit :=
  (((plain (sendDerivation j hj), plain .unit), dead), plain .unit)

/-- The unreachable leaf sends the reply `r`. -/
def deadSend : LeafFill RelayOp (replyCtx.snoc .unit) .unit := plain (sendDerivation 1 rfl)

/-- The unreachable leaf does nothing. -/
def deadUnit : LeafFill RelayOp (replyCtx.snoc .unit) .unit := plain .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example
