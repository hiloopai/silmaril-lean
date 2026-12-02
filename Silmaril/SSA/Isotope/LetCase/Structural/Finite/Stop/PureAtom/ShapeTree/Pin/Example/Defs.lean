module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # A compound pure payload pinned by its shape, re-tested after a request

`pick : atom → (atom × atom) + unit` is declared pure; `get : atom → atom`
and `keep : atom → unit` are requests. Over one input atom `x`:

  `progOf X = case pick(x) of inl p ⇒ dispatch p at (a, b): r ← get(x); X`
  `                         | inr _ ⇒ ()`

with `X` over `x, b, a, r`. The payload `p` is opened at its shape `(a, b)`.
- `retest`: `case pick(x) of inl q ⇒ (let (c, d) = q in keep(d)) | inr _ ⇒ ()`,
  the same pure call again after the request;
- `keepB`: `keep(b)`;
- `onReply`: the same test on the reply, `pick(r)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample

open LocallyNameless (Tm)

abbrev prodTy : Ty Unit := .product (.base ()) (.base ())
abbrev replyTy : Ty Unit := .coprod prodTy .unit

inductive RbOp where
  | pick
  | get
  | keep
  deriving DecidableEq

instance : HasTy RbOp (Ty Unit) where
  src
    | _ => .base ()
  trg
    | .pick => replyTy
    | .get => .base ()
    | .keep => .unit

instance : HasEff RbOp Bool where
  eff
    | .pick => false
    | _ => true

theorem pick_trg : instrTrg (τ := Ty Unit) RbOp.pick = .coprod prodTy .unit := rfl

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- `keep(i); ()`. -/
abbrev keepT {n : Nat} (i : Fin n) : Tm Empty RbOp n := .let₁ (.op .keep (.bv i)) .unit

/-- The continuation at the payload's only shape `(a, b)`. -/
def famP (Y : Tm Empty RbOp 3) : (s : Shape prodTy) → Tm Empty RbOp (s.extend oneAtom).1
  | .pair (.atom ()) (.atom ()) => Y

def progOf (X : Tm Empty RbOp 4) : Tm Empty RbOp 1 :=
  .case (.op .pick (.bv 0)) (Shape.disp prodTy oneAtom (famP (.let₁ (.op .get (.bv 2)) X))) .unit

/-- `case pick(t) of inl q ⇒ (let (c, d) = q in keep(d)) | inr _ ⇒ ()`. -/
abbrev testOn (t : Fin 4) : Tm Empty RbOp 4 := .case (.op .pick (.bv t)) (.let₂ (.bv 0) (keepT 0)) .unit

def retest : Tm Empty RbOp 4 := testOn 3
def keepB : Tm Empty RbOp 4 := keepT 2
def onReply : Tm Empty RbOp 4 := testOn 0

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PinExample
