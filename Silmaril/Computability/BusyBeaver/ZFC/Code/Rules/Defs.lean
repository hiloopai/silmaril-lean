module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Subst.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Defs

/-! # Explicit codes for the local rule checks

Tests return zero on acceptance. Optional results use zero for `none` and one more than
the encoded value for `some`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.RuleCode

open Nat.Partrec (Code)
open PartrecCode

/-- Encoded results of the binding-rule premise functions. -/
def encOptPremise : Option (List Nat × Nat) → Nat
  | none => 0
  | some (l, b) => Nat.pair (encList l) b + 1

def encOptPair : Option (Nat × Nat) → Nat
  | none => 0
  | some (a, b) => Nat.pair a b + 1

def encOptTriple : Option (Nat × List Nat × Nat) → Nat
  | none => 0
  | some (a, l, c) => Nat.pair a (Nat.pair (encList l) c) + 1

/-- Projections from right-nested pairs. -/
def p1 : Code := .left
def p2 : Code := Code.left.comp .right
def p3 : Code := Code.left.comp (Code.right.comp .right)
def p4 : Code := Code.left.comp (Code.right.comp (Code.right.comp .right))
def r2 : Code := Code.right.comp .right
def r3 : Code := Code.right.comp (Code.right.comp .right)
def r4 : Code := Code.right.comp (Code.right.comp (Code.right.comp .right))

def tagOf (c : Code) : Code := Code.left.comp (divMod32.comp c)
def payloadOf (c : Code) : Code := Code.right.comp (divMod32.comp c)

/-- `32 * c + k`. -/
def tagged (k : Nat) (c : Code) : Code := call₂ add (call₂ mul (.const 32) c) (.const k)

/-- Zero exactly when `x ∈ l`, on input `pair (encList l) x`. -/
def listMem : Code :=
  Code.right.comp ((listFold (ifZero (call₂ dist .left (Code.left.comp .right))
      (Code.left.comp Code.right |>.pair .zero) .right)).comp
    (Code.left.pair (Code.right.pair (.const 1))))

/-- `checkHypothesis` on `pair scope (pair (encList context) goal)`. -/
def hypothesis : Code :=
  ifZero (ScopeCode.wellScoped.comp (p1.pair r2)) (listMem.comp (p2.pair r2)) (.const 1)

/-- `checkReflexivity` on `pair scope (pair index goal)`. -/
def reflexivity : Code :=
  ifZero (call₂ sub p1 p2) (.const 1)
    (ifZero (call₂ dist r2 (tagged 2 (p2.pair p2))) .zero (.const 1))

/-- `allIntroPremise` on `pair scope (pair (encList context) goal)`. -/
def allIntro : Code :=
  ifZero (call₂ dist (tagOf r2) (.const 9))
    (ifZero (ScopeCode.wellScoped.comp (p1.pair r2))
      (ifZero (SubstCode.weakenContext.comp (p1.pair p2)) .zero
        (Code.succ.comp ((pred.comp (SubstCode.weakenContext.comp (p1.pair p2))).pair
          (payloadOf r2))))
      .zero)
    .zero

/-- `allElimPremise` on `pair scope (pair body (pair index goal))`. -/
def allElim : Code :=
  ifZero (call₂ dist (SubstCode.instantiate.comp (p1.pair (p3.pair p2))) (Code.succ.comp r3))
    (Code.succ.comp (tagged 9 p2)) .zero

/-- `exIntroPremise` on `pair scope (pair index goal)`. -/
def exIntro : Code :=
  ifZero (call₂ dist (tagOf r2) (.const 10))
    (SubstCode.instantiate.comp (p1.pair (p2.pair (payloadOf r2)))) .zero

/-- `exElimPremises` on `pair scope (pair (encList context) (pair body goal))`. -/
def exElim : Code :=
  let widened := SubstCode.weakenContext.comp (p1.pair p2)
  let conclusion := SubstCode.weaken.comp (p1.pair r3)
  ifZero (ScopeCode.wellScoped.comp ((Code.succ.comp p1).pair p3))
    (ifZero widened .zero (ifZero conclusion .zero
      (Code.succ.comp ((tagged 10 p3).pair
        ((Code.succ.comp (p3.pair (pred.comp widened))).pair (pred.comp conclusion))))))
    .zero

/-- `eqSubPremises` on `pair scope (pair body (pair x (pair y goal)))`. -/
def eqSub : Code :=
  let source := SubstCode.instantiate.comp (p1.pair (p3.pair p2))
  ifZero (call₂ dist (SubstCode.instantiate.comp (p1.pair (p4.pair p2))) (Code.succ.comp r4))
    (ifZero source .zero
      (Code.succ.comp ((tagged 2 (p3.pair p4)).pair (pred.comp source))))
    .zero

end Silmaril.Computability.BusyBeaver.ZFC.RuleCode
