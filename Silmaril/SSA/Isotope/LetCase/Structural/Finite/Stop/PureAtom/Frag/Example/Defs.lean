module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs

/-! # A payload-dependent key, as LetCase syntax

`find, look : atom → atom + unit` are declared pure and `relay : atom →
atom` is a request. Over one input atom `x`, the terms are written directly
as LetCase syntax:

- `t₁ = case find(x) of inl a ⇒ (case look(a) of inl c ⇒ r ← relay(c); ()
  | inr ⇒ ()) | inr ⇒ ()`. The key `look(a)` uses the payload `a` of the
  enclosing case, with no request in between, and the request uses the
  payload `c` of `look(a)`.
- `t₂`: as `t₁`, but relays `a`.
- `t₃ = let y = x in …t₁ over y…`, a `let` read by beta.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive FgOp where
  | find
  | look
  | relay
  deriving DecidableEq

instance : HasTy FgOp (Ty Unit) where
  src _ := .base ()
  trg
    | .relay => .base ()
    | _ => .coprod (.base ()) .unit

instance : HasEff FgOp Bool where
  eff
    | .relay => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev c1 : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())
abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

theorem find_trg : instrTrg (τ := Ty Unit) FgOp.find = ansTy := rfl
theorem look_trg : instrTrg (τ := Ty Unit) FgOp.look = ansTy := rfl

/-- `case find(x) of inl a ⇒ (case look(a) of inl c ⇒ r ← relay(j); () | inr ⇒ ()) | inr ⇒ ()`,
relaying `c` (`j = 0`) or `a` (`j = 1`). -/
def tRelay (j : Fin 3) : Tm Empty FgOp 1 :=
  .case (.op .find (.bv 0))
    (.case (.op .look (.bv 0)) (.let₁ (.op .relay (.bv j)) .unit) .unit) .unit

def t₁ : Tm Empty FgOp 1 := tRelay 0
def t₂ : Tm Empty FgOp 1 := tRelay 1

/-- `let y = x in …`, with the program over `y`. -/
def t₃ : Tm Empty FgOp 1 :=
  .let₁ (.bv 0) (.case (.op .find (.bv 0))
    (.case (.op .look (.bv 0)) (.let₁ (.op .relay (.bv 0)) .unit) .unit) .unit)

/-- The typing of `tRelay j`. -/
def dRelay (j : Fin 3) (hj : c2.get j = .base ()) : Derivation FgOp Γ₀ oneAtom (tRelay j) .unit :=
  .case (opDerivation find_trg (varDerivation (Φ := FgOp) (Δ := oneAtom) 0 rfl))
    (.case (opDerivation look_trg (varDerivation (Φ := FgOp) (Δ := c1) 0 rfl))
      (.let₁ (.op (f := FgOp.relay) (varDerivation (Φ := FgOp) (Δ := c2) j hj)) .unit) .unit) .unit

def d₁ : Derivation FgOp Γ₀ oneAtom t₁ .unit := dRelay 0 rfl
def d₂ : Derivation FgOp Γ₀ oneAtom t₂ .unit := dRelay 1 rfl

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example
