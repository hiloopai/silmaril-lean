module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Defs

/-! # Different terminal spines after a lookup

`find : atom → atom + unit` is declared pure. `ping : atom → empty` and
`send : atom → unit` are requests; `ping` never replies. Over one input atom
`x`, the shared tree is `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`.
At the left leaf, slot `0` is the payload `a` and slot `1` is `x`.

Each program supplies its own terminal spine at the left leaf:
- `pingThenA`: `ping(a); send(a)`;
- `pingThenX`: `ping(a); send(x); send(x)`;
- `sendInput`: `send(x)`;
- `sendPayload`: `send(a)`.

Every spine ends with the body `()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive PingOp where
  | find
  | ping
  | send
  deriving DecidableEq

instance : HasTy PingOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .ping => .empty
    | .send => .unit

instance : HasEff PingOp Bool where
  eff
    | .find => false
    | .ping => true
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev payloadCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev pingCtx : BoundCtx (Ty Unit) 3 := payloadCtx.snoc .empty

theorem find_trg : instrTrg (τ := Ty Unit) PingOp.find = .coprod (.base ()) .unit := rfl

/-- `case find(x) of inl a ⇒ leaf | inr _ ⇒ leaf`. -/
def tree : ControlTree PingOp oneAtom := .node .find (.var 0 () rfl) find_trg .leaf .leaf

/-- `send(j); ()`. -/
def sendSpine {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Spine PingOp Δ :=
  .step .send (.var j () hj) .done

/-- A spine followed by `()`. -/
def withUnit {n : Nat} {Δ : BoundCtx (Ty Unit) n} (sp : Spine PingOp Δ) : SpineLeaf PingOp Δ .unit :=
  ⟨sp, .unit, .unit⟩

/-- `ping(a); send(a); ()`. -/
def pingThenA : SpineLeaf PingOp payloadCtx .unit :=
  withUnit (.step .ping (.var 0 () rfl) (sendSpine (Δ := pingCtx) 1 rfl))

/-- `ping(a); send(x); send(x); ()`. -/
def pingThenX : SpineLeaf PingOp payloadCtx .unit :=
  withUnit (.step .ping (.var 0 () rfl) (.step .send (.var 2 () rfl)
    (sendSpine (Δ := pingCtx.snoc .unit) 3 rfl)))

/-- `send(x); ()`. -/
def sendInput : SpineLeaf PingOp payloadCtx .unit := withUnit (sendSpine 1 rfl)

/-- `send(a); ()`. -/
def sendPayload : SpineLeaf PingOp payloadCtx .unit := withUnit (sendSpine 0 rfl)

/-- The tree with `L` at the left leaf and `()` at the right leaf. -/
def fill (L : SpineLeaf PingOp payloadCtx .unit) : tree.SpineFill .unit :=
  (L, withUnit .done)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example
