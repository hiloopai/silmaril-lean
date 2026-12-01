module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs

/-! # A request between two lookups

`find : atom → atom + unit` is declared pure. `relay : atom → atom` and
`send : atom → unit` are requests. Over one input atom `x`, the shared tree
is

```
case find(x) of
| inl a ⇒ r ← relay(a);
    case find(r) of
    | inl b ⇒ leaf₁
    | inr _ ⇒ leaf₂
| inr _ ⇒ leaf₃
```

The request argument uses the case payload `a`, and the later key
`find(r)` uses the request reply `r`. At `leaf₁`, slot `0` is `b`, `1` is
`r`, `2` is `a` and `3` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive RelayOp where
  | find
  | relay
  | send
  deriving DecidableEq

instance : HasTy RelayOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .relay => .base ()
    | .send => .unit

instance : HasEff RelayOp Bool where
  eff
    | .find => false
    | .relay => true
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev payloadCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev replyCtx : BoundCtx (Ty Unit) 3 := payloadCtx.snoc (.base ())
abbrev leafCtx : BoundCtx (Ty Unit) 4 := replyCtx.snoc (.base ())

theorem find_trg : instrTrg (τ := Ty Unit) RelayOp.find = .coprod (.base ()) .unit := rfl

/-- `case find(r) of inl b ⇒ leaf₁ | inr _ ⇒ leaf₂`. -/
def afterReply : ControlTree RelayOp replyCtx :=
  .node .find (.var 0 () rfl) find_trg .leaf .leaf

/-- `r ← relay(a); …`. -/
def onPayload : ControlTree RelayOp payloadCtx := .req .relay (.var 0 () rfl) afterReply

/-- The shared tree. -/
def tree : ControlTree RelayOp oneAtom := .node .find (.var 0 () rfl) find_trg onPayload .leaf

/-- A leaf with no queries. -/
def plain {n : Nat} {Δ : BoundCtx (Ty Unit) n} {t : Tm Empty RelayOp n}
    (d : Derivation RelayOp Γ₀ Δ t .unit) : LeafFill RelayOp Δ .unit :=
  ⟨0, Fin.elim0, t, d⟩

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation RelayOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := RelayOp.send) (varDerivation j hj)

/-- `leaf₁` sends slot `j`; the other leaves do nothing. -/
def sendAt (j : Fin 4) (hj : leafCtx.get j = .base ()) : tree.Fill .unit :=
  ((plain (sendDerivation j hj), plain .unit), plain .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example
