module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs

/-! # Looking up again with the same operator

`find : atom → atom + unit` is declared pure and `send` is a request, over
one input atom `x`. Every program starts with `case find(x) of inl a ⇒ …`.
- In `findPayload` the left branch runs `b ← find(a)`. Its key is distinct
  from `find(x)`, but equals it in an input where the payload is `x`.
- In `findAgain` the left branch repeats `find(x)` exactly.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive FindOp where
  | find
  | send
  deriving DecidableEq

instance : HasTy FindOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff FindOp Bool where
  eff
    | .find => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def input : Symbol oneAtom (instrSrc (τ := Ty Unit) FindOp.find) := .var 0 () rfl

theorem find_trg : instrTrg (τ := Ty Unit) FindOp.find = .coprod (.base ()) .unit := rfl

/-- `find(a)` on the found payload. -/
def findPayload : Fin 1 → Query FindOp (oneAtom.snoc (.base ())) := fun _ => ⟨.find, .var 0 () rfl⟩

def noQueries : Fin 0 → Query FindOp (oneAtom.snoc .unit) := Fin.elim0

abbrev leftCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc ansTy

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation FindOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := FindOp.send) (varDerivation j hj)

/-- When the second lookup finds `b`, send `b`. -/
def sendSecond : Tm Empty FindOp 3 := .case (.bv 0) (.op .send (.bv 0)) .unit

/-- When the second lookup finds something, send the first payload `a`. -/
def sendFirst : Tm Empty FindOp 3 := .case (.bv 0) (.op .send (.bv 2)) .unit

def sendSecondDerivation : Derivation FindOp Γ₀ leftCtx sendSecond .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

def sendFirstDerivation : Derivation FindOp Γ₀ leftCtx sendFirst .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 2 rfl) .unit

def lookupDerivation {b : Tm Empty FindOp 3} (d : Derivation FindOp Γ₀ leftCtx b .unit) :
    Derivation FindOp Γ₀ oneAtom (.case (.op .find (input.term (Φ := FindOp)))
      (bindQueries findPayload b) (bindQueries noQueries .unit)) .unit :=
  .case (opDerivation find_trg input.derivation) (bindDerivation findPayload d)
    (bindDerivation noQueries .unit)

/-- `case find(x) of inl a ⇒ (y ← find(x); case y of inl c ⇒ send(c) | inr _ ⇒ ()) | inr _ ⇒ ()`. -/
def findAgain : Tm Empty FindOp 1 :=
  .case (.op .find (.bv 0))
    (.let₁ (.op .find (.bv 1)) (.case (.bv 0) (.op .send (.bv 0)) .unit)) .unit

/-- `case find(x) of inl a ⇒ send(a) | inr _ ⇒ ()`. -/
def sendOnce : Tm Empty FindOp 1 := .case (.op .find (.bv 0)) (.op .send (.bv 0)) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example
