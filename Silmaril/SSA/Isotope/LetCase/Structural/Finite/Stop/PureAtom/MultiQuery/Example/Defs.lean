module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Defs

/-! # Two lookups with atom payloads

`find : atom → atom + unit` is declared pure and `send : atom → unit` is a
request. The input context has two atoms: `x` (slot `1`) and `y` (slot `0`).

- `distinct` binds `find x` and then `find y`. In some inputs `x` and `y` are
  the same atom, and then the two queries alias.
- `shared` binds `find x` twice.

After both bindings the second answer is slot `0` and the first is slot `1`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive PayOp where
  | find
  | send
  deriving DecidableEq

instance : HasTy PayOp (Ty Unit) where
  src _ := .base ()
  trg
    | .find => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff PayOp Bool where
  eff
    | .find => false
    | .send => true

abbrev twoAtoms : BoundCtx (Ty Unit) 2 := (BoundCtx.nil.snoc (.base ())).snoc (.base ())

abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def findX : Query PayOp twoAtoms := ⟨.find, .var 1 () rfl⟩
def findY : Query PayOp twoAtoms := ⟨.find, .var 0 () rfl⟩

/-- `find x`, then `find y`. -/
def distinct : Fin 2 → Query PayOp twoAtoms := Fin.cases findX (fun _ => findY)

/-- `find y`, then `find x`. -/
def swapped : Fin 2 → Query PayOp twoAtoms := Fin.cases findY (fun _ => findX)

/-- `find x`, twice. -/
def shared : Fin 2 → Query PayOp twoAtoms := fun _ => findX

abbrev answers : BoundCtx (Ty Unit) 4 := (twoAtoms.snoc ansTy).snoc ansTy

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation PayOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := PayOp.send) (varDerivation j hj)

/-- When answer `j` (slot `1` first, slot `0` second) finds an atom, send it. -/
def sendAnswer (j : Fin 4) : Tm Empty PayOp 4 := .case (.bv j) (.op .send (.bv 0)) .unit

def sendAnswerDerivation (j : Fin 4) (hj : answers.get j = ansTy) :
    Derivation PayOp Γ₀ answers (sendAnswer j) .unit :=
  .case (varDerivation j hj) (sendDerivation 0 rfl) .unit

/-- When both answers find atoms `a` (first) and `b` (second), send `a`
then `b`. -/
def sendAB : Tm Empty PayOp 4 :=
  .case (.bv 1) (.case (.bv 1) (.let₁ (.op .send (.bv 1)) (.op .send (.bv 1))) .unit) .unit

/-- The same, sending `b` then `a`. -/
def sendBA : Tm Empty PayOp 4 :=
  .case (.bv 1) (.case (.bv 1) (.let₁ (.op .send (.bv 0)) (.op .send (.bv 2))) .unit) .unit

def sendABDerivation : Derivation PayOp Γ₀ answers sendAB .unit :=
  .case (varDerivation 1 rfl)
    (.case (varDerivation 1 rfl) (.let₁ (sendDerivation 1 rfl) (sendDerivation 1 rfl)) .unit)
    .unit

def sendBADerivation : Derivation PayOp Γ₀ answers sendBA .unit :=
  .case (varDerivation 1 rfl)
    (.case (varDerivation 1 rfl) (.let₁ (sendDerivation 0 rfl) (sendDerivation 2 rfl)) .unit)
    .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery.Example
