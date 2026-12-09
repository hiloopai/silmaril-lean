module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # Three test segments around two requests, as control trees

`find, look : atom → atom + unit` are declared pure; `relay : atom → atom`
and `send : atom → unit` are requests. Over one input atom `x`:

- `progX`: `find(x)`; on `inl a`, `r₁ ← relay(a)`; `find(r₁)`; on `inl b`,
  `r₂ ← relay(b)`; then `look(x)`, sending its payload `c` or `b`.
- `progY`: as `progX`, but `look(x)` is tested after `find(r₁) = inl b`,
  before `r₂ ← relay(b)`. In a common basis, `look(x)` is pinned there, so
  the `look(x)` of `progX` is a repeat created after the first request.
- `progX'`: as `progX`, but sends `b` on both branches of `look(x)`.

Every leaf returns `()`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive ClOp where
  | find
  | look
  | relay
  | send
  deriving DecidableEq

instance : HasTy ClOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff ClOp Bool where
  eff
    | .relay => true
    | .send => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) ClOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) ClOp.look = ansTy := rfl

abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())
abbrev c4 : BoundCtx (Ty Unit) 5 := c3.snoc (.base ())

/-- `()`. -/
def unitLeaf {n : Nat} {Θ : BoundCtx (Ty Unit) n} : LeafFill ClOp Θ .unit :=
  ⟨0, Fin.elim0, .unit, .unit⟩

/-- `send(j); ()`. -/
def sendT {n : Nat} {Θ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Θ.get j = .base ()) :
    ControlTree ClOp Θ :=
  .req .send (.var j () hj) .leaf

/-- After `r₂ ← relay(b)` in `progX`: `look(x)`, sending `c` or `b`. -/
def stageX3 : ControlTree ClOp c4 :=
  .node .look (.var 4 () rfl) look_trg (sendT (Θ := c4.snoc (.base ())) 0 rfl)
    (sendT (Θ := c4.snoc .unit) 2 rfl)

/-- As `stageX3`, but sending `b` on both branches. -/
def stageX3' : ControlTree ClOp c4 :=
  .node .look (.var 4 () rfl) look_trg (sendT (Θ := c4.snoc (.base ())) 2 rfl)
    (sendT (Θ := c4.snoc .unit) 2 rfl)

/-- After `r₁ ← relay(a)`: `find(r₁)`; on `inl b`, `r₂ ← relay(b)`, then `s`. -/
def stage2 (s : ControlTree ClOp c4) : ControlTree ClOp c2 :=
  .node .find (.var 0 () rfl) find_trg (.req .relay (.var 0 () rfl) s) .leaf

/-- `find(x)`; on `inl a`, `r₁ ← relay(a)`, then `s`. -/
def root (s : ControlTree ClOp c2) : ControlTree ClOp oneAtom :=
  .node .find (.var 0 () rfl) find_trg (.req .relay (.var 0 () rfl) s) .leaf

def progX : ControlTree ClOp oneAtom := root (stage2 stageX3)
def progX' : ControlTree ClOp oneAtom := root (stage2 stageX3')

def progY : ControlTree ClOp oneAtom :=
  root (.node .find (.var 0 () rfl) find_trg
    (.node .look (.var 3 () rfl) look_trg
      (.req .relay (.var 1 () rfl) (sendT (Θ := (c3.snoc (.base ())).snoc (.base ())) 1 rfl))
      (.req .relay (.var 1 () rfl) (sendT (Θ := (c3.snoc .unit).snoc (.base ())) 2 rfl)))
    .leaf)

def fillX : progX.Fill .unit := (((unitLeaf, unitLeaf), unitLeaf), unitLeaf)
def fillX' : progX'.Fill .unit := (((unitLeaf, unitLeaf), unitLeaf), unitLeaf)
def fillY : progY.Fill .unit := (((unitLeaf, unitLeaf), unitLeaf), unitLeaf)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example
