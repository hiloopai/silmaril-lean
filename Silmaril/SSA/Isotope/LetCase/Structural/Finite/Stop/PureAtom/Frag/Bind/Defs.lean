module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs

/-! # A let-bound case with a request, as LetCase syntax

`find : atom → atom + unit` is declared pure; `relay : atom → atom` and
`send : atom → unit` are requests. Over one input atom `x`:

- `t = let y = (case find(x) of inl a ⇒ (r ← relay(a); r) | inr ⇒ x) in
  send(y); ()`. The bound computation issues a request in one branch, and
  its result is consumed by a request of the continuation.
- `n`: its normal form, `case find(x) of inl a ⇒ (r ← relay(a); send(r))
  | inr ⇒ send(x)`.
- `nArg`: as `n`, but sends `a` instead of `r`.
- `nOrd`: as `n`, but sends `a` before relaying it.
- `tInl = case (inl x) of inl y ⇒ send(y) | inr ⇒ ()` and
  `tPair = let (y, z) = (x, x) in send(z)`: a statically built injection and
  pair.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive BdOp where
  | find
  | relay
  | send
  deriving DecidableEq

instance : HasTy BdOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .relay => .base ()
    | .send => .unit

instance : HasEff BdOp Bool where
  eff
    | .find => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) BdOp.find = ansTy := rfl

/-- `send(j); ()`. -/
abbrev sendT {n : Nat} (j : Fin n) : Tm Empty BdOp n := .let₁ (.op .send (.bv j)) .unit

/-- The bound computation `case find(x) of inl a ⇒ (r ← relay(a); r) | inr ⇒ x`. -/
def bound : Tm Empty BdOp 1 := .case (.op .find (.bv 0)) (.let₁ (.op .relay (.bv 0)) (.bv 0)) (.bv 1)

def t : Tm Empty BdOp 1 := .let₁ bound (sendT 0)

/-- `case find(x) of inl a ⇒ (r ← relay(a); send(j)) | inr ⇒ send(x)`. -/
def nSend (j : Fin 3) : Tm Empty BdOp 1 :=
  .case (.op .find (.bv 0)) (.let₁ (.op .relay (.bv 0)) (sendT j)) (sendT 1)

def n : Tm Empty BdOp 1 := nSend 0
def nArg : Tm Empty BdOp 1 := nSend 1

def nOrd : Tm Empty BdOp 1 :=
  .case (.op .find (.bv 0)) (.let₁ (.op .send (.bv 0)) (.let₁ (.op .relay (.bv 1)) .unit)) (sendT 1)

def tInl : Tm Empty BdOp 1 := .case (.inl (.bv 0)) (sendT 0) .unit

def tPair : Tm Empty BdOp 1 := .let₂ (.pair (.bv 0) (.bv 0)) (sendT 0)

/-- The typing of `nSend j`. -/
def dSend (j : Fin 3) (hj : c2.get j = .base ()) : Derivation BdOp Γ₀ oneAtom (nSend j) .unit :=
  .case (opDerivation find_trg (varDerivation (Φ := BdOp) (Δ := oneAtom) 0 rfl))
    (.let₁ (.op (f := BdOp.relay) (varDerivation (Φ := BdOp) (Δ := c1) 0 rfl))
      (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := c2) j hj)) .unit))
    (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := oneAtom.snoc .unit) 1 rfl)) .unit)

def dN : Derivation BdOp Γ₀ oneAtom n .unit := dSend 0 rfl
def dArg : Derivation BdOp Γ₀ oneAtom nArg .unit := dSend 1 rfl

def dOrd : Derivation BdOp Γ₀ oneAtom nOrd .unit :=
  .case (opDerivation find_trg (varDerivation (Φ := BdOp) (Δ := oneAtom) 0 rfl))
    (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := c1) 0 rfl))
      (.let₁ (.op (f := BdOp.relay) (varDerivation (Φ := BdOp) (Δ := c1.snoc .unit) 1 rfl)) .unit))
    (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := oneAtom.snoc .unit) 1 rfl)) .unit)

/-- The typing of `t`. -/
def dT : Derivation BdOp Γ₀ oneAtom t .unit :=
  .let₁ (.case (opDerivation find_trg (varDerivation (Φ := BdOp) (Δ := oneAtom) 0 rfl))
      (.let₁ (.op (f := BdOp.relay) (varDerivation (Φ := BdOp) (Δ := c1) 0 rfl))
        (varDerivation (Φ := BdOp) (Δ := c2) 0 rfl))
      (varDerivation (Φ := BdOp) (Δ := oneAtom.snoc .unit) 1 rfl))
    (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := oneAtom.snoc (.base ())) 0 rfl)) .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind
