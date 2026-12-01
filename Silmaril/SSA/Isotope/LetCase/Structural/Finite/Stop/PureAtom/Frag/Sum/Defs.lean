module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs

/-! # A request with a sum reply, as LetCase syntax

`poll : atom → atom + atom`, `stop : atom → atom + empty` and
`send : atom → unit` are requests; `look : atom → atom + unit` is declared
pure. Over one input atom `x`:

- `t = case poll(x) of inl a ⇒ (case look(a) of inl ⇒ send(a) | inr ⇒ ())
  | inr b ⇒ send(b)`. The left payload keys a pure test and is forwarded;
  the right payload is forwarded.
- `tReq = r ← poll(x); case r of inl a ⇒ … | inr b ⇒ …`: the same branches,
  the reply bound whole and then inspected.
- `tL`: as `t`, but sends `x` instead of `a` on the left. `tR`: as `t`, but
  sends `x` instead of `b` on the right.
- `bound = case poll(x) of inl a ⇒ a | inr b ⇒ b`, `tBind = let y = bound in
  send(y)`, and its normal form `nBind = case poll(x) of inl a ⇒ send(a) |
  inr b ⇒ send(b)`.
- `s = case stop(x) of inl a ⇒ send(a) | inr e ⇒ send(x)`, `s'` with `()` on
  the empty branch, and `sNo = send(x)`, without the request.
- `retWhole = r ← poll(x); r` and `retSplit = case poll(x) of inl a ⇒ inl a
  | inr b ⇒ inr b`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive SmOp where
  | poll
  | stop
  | look
  | send
  deriving DecidableEq

instance : HasTy SmOp (Ty Unit) where
  src _ := .base ()
  trg
    | .poll => .coprod (.base ()) (.base ())
    | .stop => .coprod (.base ()) .empty
    | .look => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff SmOp Bool where
  eff
    | .look => false
    | _ => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
/-- `x, a` (or `x, b`). -/
abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev sumTy : Ty Unit := .coprod (.base ()) (.base ())

theorem poll_trg : instrTrg (τ := Ty Unit) SmOp.poll = sumTy := rfl
theorem stop_trg : instrTrg (τ := Ty Unit) SmOp.stop = .coprod (.base ()) .empty := rfl
theorem look_trg : instrTrg (τ := Ty Unit) SmOp.look = .coprod (.base ()) .unit := rfl

/-- `send(j); ()`. -/
abbrev sendT {n : Nat} (j : Fin n) : Tm Empty SmOp n := .let₁ (.op .send (.bv j)) .unit

/-- `case look(a) of inl ⇒ send(j) | inr ⇒ ()`, over `x, a`. -/
def left (j : Fin 3) : Tm Empty SmOp 2 := .case (.op .look (.bv 0)) (sendT j) .unit

def t : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (left 1) (sendT 0)
def tReq : Tm Empty SmOp 1 :=
  .let₁ (.op .poll (.bv 0)) (.case (.bv 0) (Tm.underBinder (left 1)) (Tm.underBinder (sendT 0)))
def tL : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (left 2) (sendT 0)
def tR : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (left 1) (sendT 1)

def bound : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (.bv 0) (.bv 0)
def tBind : Tm Empty SmOp 1 := .let₁ bound (sendT 0)
def nBind : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (sendT 0) (sendT 0)

def s : Tm Empty SmOp 1 := .case (.op .stop (.bv 0)) (sendT 0) (sendT 1)
def s' : Tm Empty SmOp 1 := .case (.op .stop (.bv 0)) (sendT 0) .unit
def sNo : Tm Empty SmOp 1 := sendT 0

def retWhole : Tm Empty SmOp 1 := .let₁ (.op .poll (.bv 0)) (.bv 0)
def retSplit : Tm Empty SmOp 1 := .case (.op .poll (.bv 0)) (.inl (.bv 0)) (.inr (.bv 0))

/-- The typing of `send(j)`. -/
def dSend {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    Derivation SmOp Γ₀ Γ (sendT j) .unit :=
  .let₁ (.op (f := SmOp.send) (varDerivation (Φ := SmOp) (Δ := Γ) j hj)) .unit

def dLeft (j : Fin 3) (hj : (c1.snoc (.base ())).get j = .base ()) :
    Derivation SmOp Γ₀ c1 (left j) .unit :=
  .case (opDerivation look_trg (varDerivation (Φ := SmOp) (Δ := c1) 0 rfl)) (dSend j hj) .unit

def dPoll : Derivation SmOp Γ₀ oneAtom (.op .poll (.bv 0)) sumTy :=
  opDerivation poll_trg (varDerivation (Φ := SmOp) (Δ := oneAtom) 0 rfl)

def dT : Derivation SmOp Γ₀ oneAtom t .unit := .case dPoll (dLeft 1 rfl) (dSend 0 rfl)
def dTL : Derivation SmOp Γ₀ oneAtom tL .unit := .case dPoll (dLeft 2 rfl) (dSend 0 rfl)
def dTR : Derivation SmOp Γ₀ oneAtom tR .unit := .case dPoll (dLeft 1 rfl) (dSend 1 rfl)

def dStop : Derivation SmOp Γ₀ oneAtom (.op .stop (.bv 0)) (.coprod (.base ()) .empty) :=
  opDerivation stop_trg (varDerivation (Φ := SmOp) (Δ := oneAtom) 0 rfl)

def dS : Derivation SmOp Γ₀ oneAtom s .unit := .case dStop (dSend 0 rfl) (dSend 1 rfl)
def dS' : Derivation SmOp Γ₀ oneAtom s' .unit := .case dStop (dSend 0 rfl) .unit
def dSNo : Derivation SmOp Γ₀ oneAtom sNo .unit := dSend 0 rfl

def dRetWhole : Derivation SmOp Γ₀ oneAtom retWhole sumTy :=
  .let₁ dPoll (varDerivation (Φ := SmOp) (Δ := oneAtom.snoc sumTy) 0 rfl)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum
