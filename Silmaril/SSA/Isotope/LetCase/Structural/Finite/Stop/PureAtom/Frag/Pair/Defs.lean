module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs

/-! # A request with a product reply, as LetCase syntax

`fetch : atom → atom × atom` and `send : atom → unit` are requests;
`look : atom → atom + unit` is declared pure. Over one input atom `x`:

- `t = let (a, b) = fetch(x) in case look(a) of inl ⇒ send(b) | inr ⇒ send(a)`.
  The first component keys a pure test; the second is forwarded to a later
  request on one branch, the first on the other.
- `tSplit = r ← fetch(x); let (a, b) = r in …`: the same body, with the
  reply bound whole and then destructured.
- `tBind = let y = (let (a, b) = fetch(x) in case look(a) of inl ⇒ b | inr ⇒ a)
  in send(y)`: the pair request inside a bound computation.
- `tSwap`: as `t`, but sends `a` on the `inl` branch.
- `retPair = let (a, b) = fetch(x) in (a, b)` and `retWhole = r ← fetch(x); r`:
  the reply destructured and rebuilt, against the reply returned whole.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive PrOp where
  | fetch
  | look
  | send
  deriving DecidableEq

instance : HasTy PrOp (Ty Unit) where
  src _ := .base ()
  trg
    | .fetch => .product (.base ()) (.base ())
    | .look => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff PrOp Bool where
  eff
    | .look => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
/-- `x, a, b`. -/
abbrev pc : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())
abbrev pairTy : Ty Unit := .product (.base ()) (.base ())

theorem fetch_trg : instrTrg (τ := Ty Unit) PrOp.fetch = pairTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) PrOp.look = .coprod (.base ()) .unit := rfl

/-- `send(j); ()`. -/
abbrev sendT {n : Nat} (j : Fin n) : Tm Empty PrOp n := .let₁ (.op .send (.bv j)) .unit

/-- `case look(a) of inl ⇒ send(i) | inr ⇒ send(j)`, over `x, a, b`. -/
def body (i j : Fin 4) : Tm Empty PrOp 3 := .case (.op .look (.bv 1)) (sendT i) (sendT j)

/-- `send(b)` on `inl`, `send(a)` on `inr`. -/
def t : Tm Empty PrOp 1 := .let₂ (.op .fetch (.bv 0)) (body 1 2)
def tSplit : Tm Empty PrOp 1 :=
  .let₁ (.op .fetch (.bv 0)) (.let₂ (.bv 0) (Tm.underTwoBinders (body 1 2)))
/-- `send(a)` on both branches. -/
def tSwap : Tm Empty PrOp 1 := .let₂ (.op .fetch (.bv 0)) (body 2 2)

/-- `let (a, b) = fetch(x) in case look(a) of inl ⇒ b | inr ⇒ a`. -/
def bound : Tm Empty PrOp 1 := .let₂ (.op .fetch (.bv 0)) (.case (.op .look (.bv 1)) (.bv 1) (.bv 2))
def tBind : Tm Empty PrOp 1 := .let₁ bound (sendT 0)

def retPair : Tm Empty PrOp 1 := .let₂ (.op .fetch (.bv 0)) (.pair (.bv 1) (.bv 0))
def retWhole : Tm Empty PrOp 1 := .let₁ (.op .fetch (.bv 0)) (.bv 0)

/-- The typing of `body i j`. -/
def dBody (i j : Fin 4) (hi : (pc.snoc (.base ())).get i = .base ())
    (hj : (pc.snoc .unit).get j = .base ()) : Derivation PrOp Γ₀ pc (body i j) .unit :=
  .case (opDerivation look_trg (varDerivation (Φ := PrOp) (Δ := pc) 1 rfl))
    (.let₁ (.op (f := PrOp.send) (varDerivation (Φ := PrOp) (Δ := pc.snoc (.base ())) i hi)) .unit)
    (.let₁ (.op (f := PrOp.send) (varDerivation (Φ := PrOp) (Δ := pc.snoc .unit) j hj)) .unit)

/-- `fetch(x)` at its product type. -/
def dFetch : Derivation PrOp Γ₀ oneAtom (.op .fetch (.bv 0)) pairTy :=
  opDerivation fetch_trg (varDerivation (Φ := PrOp) (Δ := oneAtom) 0 rfl)

def dT : Derivation PrOp Γ₀ oneAtom t .unit := .let₂ dFetch (dBody 1 2 rfl rfl)
def dSwap : Derivation PrOp Γ₀ oneAtom tSwap .unit := .let₂ dFetch (dBody 2 2 rfl rfl)

def dRetPair : Derivation PrOp Γ₀ oneAtom retPair pairTy :=
  .let₂ dFetch (.pair (varDerivation (Φ := PrOp) (Δ := pc) 1 rfl)
    (varDerivation (Φ := PrOp) (Δ := pc) 0 rfl))
def dRetWhole : Derivation PrOp Γ₀ oneAtom retWhole pairTy :=
  .let₁ dFetch (varDerivation (Φ := PrOp) (Δ := oneAtom.snoc pairTy) 0 rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair
