module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs

/-! # Looking up the payload of a lookup

`find` and `look` are declared pure, both `atom → atom + unit`, and `send` is
a request. The input is one atom `x`. The programs run
`case find(x) of inl a ⇒ (b ← look(a); …) | inr _ ⇒ ()`.
In the left branch body, slot `0` is `look`'s answer, slot `1` is `a`, and
slot `2` is `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive LookOp where
  | find
  | look
  | send
  deriving DecidableEq

instance : HasTy LookOp (Ty Unit) where
  src _ := .base ()
  trg
    | .send => .unit
    | _ => .coprod (.base ()) .unit

instance : HasEff LookOp Bool where
  eff
    | .send => true
    | _ => false

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())
abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def input : Symbol oneAtom (instrSrc (τ := Ty Unit) LookOp.find) := .var 0 () rfl

theorem find_trg : instrTrg (τ := Ty Unit) LookOp.find = .coprod (.base ()) .unit := rfl

/-- `look(a)` on the found payload. -/
def lookPayload : Fin 1 → Query LookOp (oneAtom.snoc (.base ())) := fun _ => ⟨.look, .var 0 () rfl⟩

/-- No query in the right branch. -/
def noQueries : Fin 0 → Query LookOp (oneAtom.snoc .unit) := Fin.elim0

abbrev leftCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc ansTy

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation LookOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := LookOp.send) (varDerivation j hj)

/-- When `look` finds `b`, send `b`. -/
def sendLooked : Tm Empty LookOp 3 := .case (.bv 0) (.op .send (.bv 0)) .unit

/-- When `look` finds something, send `a` instead. -/
def sendFound : Tm Empty LookOp 3 := .case (.bv 0) (.op .send (.bv 2)) .unit

def sendLookedDerivation : Derivation LookOp Γ₀ leftCtx sendLooked .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

def sendFoundDerivation : Derivation LookOp Γ₀ leftCtx sendFound .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 2 rfl) .unit

/-- The whole program with left body `d`. -/
def lookupDerivation {b : Tm Empty LookOp 3} (d : Derivation LookOp Γ₀ leftCtx b .unit) :
    Derivation LookOp Γ₀ oneAtom (.case (.op .find (input.term (Φ := LookOp)))
      (bindQueries lookPayload b) (bindQueries noQueries .unit)) .unit :=
  .case (opDerivation find_trg input.derivation) (bindDerivation lookPayload d)
    (bindDerivation noQueries .unit)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example
