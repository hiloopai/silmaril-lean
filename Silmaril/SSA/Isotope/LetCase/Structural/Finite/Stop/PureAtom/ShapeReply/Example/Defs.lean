module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Defs

/-! # A nested sum-of-product reply, inspected and used whole

`fetch : atom → (atom × atom) + atom`, `halt : atom → empty` and
`keep : ((atom × atom) + atom) → unit` are requests; `look : atom → atom + unit`
is declared pure. Over one input atom `x`:

- `t = r ← fetch(x); case r of inl p ⇒ (let (a, b) = p in case look(b) of
  inl ⇒ keep(r) | inr ⇒ ()) | inr c ⇒ keep(r)`. The reply is inspected two
  levels deep, the nested atom `b` keys a pure test, and the whole reply is
  passed to a later request.
- `tRebuilt`: the same, passing the rebuilt values `inl (a, b)` and `inr c`.
- `tChanged`: passing `inl (a, a)` instead of `r` on the tested branch.
- `hUnit = r ← halt(x); ()` and `hKeep = r ← halt(x); keep(inr x)`: the reply
  is empty, so the reply type has no shape.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `(atom × atom) + atom`. -/
abbrev replyTy : Ty Unit := .coprod (.product (.base ()) (.base ())) (.base ())

inductive ShOp where
  | fetch
  | halt
  | look
  | keep
  deriving DecidableEq

instance : HasTy ShOp (Ty Unit) where
  src
    | .keep => replyTy
    | _ => .base ()
  trg
    | .fetch => replyTy
    | .halt => .empty
    | .look => .coprod (.base ()) .unit
    | .keep => .unit

instance : HasEff ShOp Bool where
  eff
    | .look => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

theorem fetch_trg : instrTrg (τ := Ty Unit) ShOp.fetch = replyTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) ShOp.look = .coprod (.base ()) .unit := rfl

/-- `keep(v); ()`. -/
abbrev keepT {n : Nat} (v : Tm Empty ShOp n) : Tm Empty ShOp n := .let₁ (.op .keep v) .unit

/-- The continuation over `x, r`. On `inl p`, the context of the test is
`x, r, p, a, b`; on `inr c`, it is `x, r, c`. `onTest` is what the tested
branch keeps and `onRight` what the right branch keeps. -/
def body (onTest : Tm Empty ShOp 6) (onRight : Tm Empty ShOp 3) : Tm Empty ShOp 2 :=
  .case (.bv 0) (.let₂ (.bv 0) (.case (.op .look (.bv 0)) (keepT onTest) .unit)) (keepT onRight)

def tBody : Tm Empty ShOp 2 := body (.bv 4) (.bv 1)
def tRebuiltBody : Tm Empty ShOp 2 := body (.inl (.pair (.bv 2) (.bv 1))) (.inr (.bv 0))
def tChangedBody : Tm Empty ShOp 2 := body (.inl (.pair (.bv 2) (.bv 2))) (.bv 1)

def t : Tm Empty ShOp 1 := .let₁ (.op .fetch (.bv 0)) tBody
def tRebuilt : Tm Empty ShOp 1 := .let₁ (.op .fetch (.bv 0)) tRebuiltBody
def tChanged : Tm Empty ShOp 1 := .let₁ (.op .fetch (.bv 0)) tChangedBody

def hUnit : Tm Empty ShOp 1 := .let₁ (.op .halt (.bv 0)) .unit
def hKeep : Tm Empty ShOp 1 := .let₁ (.op .halt (.bv 0)) (keepT (.inr (.bv 1)))

/-- `x, r`. -/
abbrev c2 : BoundCtx (Ty Unit) 2 := oneAtom.snoc replyTy
/-- `x, r, p, a, b`. -/
abbrev c5 : BoundCtx (Ty Unit) 5 :=
  ((c2.snoc (.product (.base ()) (.base ()))).snoc (.base ())).snoc (.base ())

/-- The typing of `body` with the given kept values. -/
def dBody {onTest : Tm Empty ShOp 6} {onRight : Tm Empty ShOp 3}
    (dTest : Derivation ShOp Γ₀ (c5.snoc (.base ())) onTest replyTy)
    (dRight : Derivation ShOp Γ₀ (c2.snoc (.base ())) onRight replyTy) :
    Derivation ShOp Γ₀ c2 (body onTest onRight) .unit :=
  .case (varDerivation (Φ := ShOp) (Δ := c2) 0 rfl)
    (.let₂ (varDerivation (Φ := ShOp) (Δ := c2.snoc (.product (.base ()) (.base ()))) 0 rfl)
      (.case (opDerivation look_trg (varDerivation (Φ := ShOp) (Δ := c5) 0 rfl))
        (.let₁ (.op (f := ShOp.keep) dTest) .unit) .unit))
    (.let₁ (.op (f := ShOp.keep) dRight) .unit)

def dFetch : Derivation ShOp Γ₀ oneAtom (.op .fetch (.bv 0)) replyTy :=
  .op (f := ShOp.fetch) (varDerivation (Φ := ShOp) (Δ := oneAtom) 0 rfl)

def dTBody : Derivation ShOp Γ₀ c2 tBody .unit :=
  dBody (varDerivation (Φ := ShOp) (Δ := c5.snoc (.base ())) 4 rfl)
    (varDerivation (Φ := ShOp) (Δ := c2.snoc (.base ())) 1 rfl)

def dChangedBody : Derivation ShOp Γ₀ c2 tChangedBody .unit :=
  dBody (.inl (.pair (varDerivation (Φ := ShOp) (Δ := c5.snoc (.base ())) 2 rfl)
      (varDerivation (Φ := ShOp) (Δ := c5.snoc (.base ())) 2 rfl)))
    (varDerivation (Φ := ShOp) (Δ := c2.snoc (.base ())) 1 rfl)

def dRebuiltBody : Derivation ShOp Γ₀ c2 tRebuiltBody .unit :=
  dBody (.inl (.pair (varDerivation (Φ := ShOp) (Δ := c5.snoc (.base ())) 2 rfl)
      (varDerivation (Φ := ShOp) (Δ := c5.snoc (.base ())) 1 rfl)))
    (.inr (varDerivation (Φ := ShOp) (Δ := c2.snoc (.base ())) 0 rfl))

def dT : Derivation ShOp Γ₀ oneAtom t .unit := .let₁ dFetch dTBody
def dTChanged : Derivation ShOp Γ₀ oneAtom tChanged .unit := .let₁ dFetch dChangedBody
def dTRebuilt : Derivation ShOp Γ₀ oneAtom tRebuilt .unit := .let₁ dFetch dRebuiltBody

def dHUnit : Derivation ShOp Γ₀ oneAtom hUnit .unit :=
  .let₁ (.op (f := ShOp.halt) (varDerivation (Φ := ShOp) (Δ := oneAtom) 0 rfl)) .unit
def dHKeep : Derivation ShOp Γ₀ oneAtom hKeep .unit :=
  .let₁ (.op (f := ShOp.halt) (varDerivation (Φ := ShOp) (Δ := oneAtom) 0 rfl))
    (.let₁ (.op (f := ShOp.keep) (.inr (varDerivation (Φ := ShOp) (Δ := oneAtom.snoc .empty) 1 rfl))) .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeReply.Example
