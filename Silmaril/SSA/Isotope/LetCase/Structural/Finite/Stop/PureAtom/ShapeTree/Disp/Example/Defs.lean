module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Example.Defs

/-! # A dispatched pair payload, re-tested after a request

Over the operators of `PinExample` (`pick : atom → (atom × atom) + unit`
pure, `get`, `keep` requests), `retestT` is the tree

  `case pick(x) of inl (a, b) ⇒ r ← get(x); case pick(x) of inl (c, e) ⇒ keep(e); ()`
  `                                                   | inr _ ⇒ ()`
  `              | inr _ ⇒ ()`

whose second test repeats the first key after a request; every leaf
returns `()` (`unitFill`).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample

open PinExample (RbOp pick_trg oneAtom ctx4)

/-- Every leaf returns `()`. -/
def unitFill : {n : Nat} → {Δ : BoundCtx (Ty Unit) n} → (T : DispTree RbOp Δ) → T.Fill .unit
  | _, _, .leaf => ⟨0, Fin.elim0, .unit, .unit⟩
  | _, _, .test _ _ _ _ l r => (fun s => unitFill (l s), fun s => unitFill (r s))
  | _, _, .req _ _ _ k => fun s => unitFill (k s)
  | _, _, .ptest _ _ _ k => fun s => unitFill (k s)

abbrev ctx3 : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())
abbrev ctx6 : BoundCtx (Ty Unit) 6 := (ctx4.snoc (.base ())).snoc (.base ())

/-- `keep(e); ()`, over `x, b, a, r, e, c`. -/
def keepNewest : DispTree RbOp ctx6 := .req .keep (.bv 0) .bv (fun _ => .leaf)

/-- `case pick(x) of inl (c, e) ⇒ keep(e); () | inr _ ⇒ ()`, over `x, b, a, r`. -/
def inner : DispTree RbOp ctx4 :=
  .test .pick (.bv 3) .bv pick_trg
    (fun s => match s with
      | .pair (.atom ()) (.atom ()) => keepNewest)
    (fun _ => .leaf)

/-- `r ← get(x); inner`, over `x, b, a`. -/
def getStep : DispTree RbOp ctx3 :=
  .req .get (.bv 2) .bv (fun s => match s with
    | .atom () => inner)

def retestT : DispTree RbOp oneAtom :=
  .test .pick (.bv 0) .bv pick_trg
    (fun s => match s with
      | .pair (.atom ()) (.atom ()) => getStep)
    (fun _ => .leaf)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispExample
