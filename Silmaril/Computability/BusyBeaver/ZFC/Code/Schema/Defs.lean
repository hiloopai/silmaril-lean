module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Named.Defs
public import Silmaril.Computability.BusyBeaver.ZFC.Code.Leaf.Defs

/-! # Explicit codes for ZF schema dispatch and the axiom leaf

`schema` computes `namedSchemaCode` on `pair k code`, `axiomGoal` computes `axiomGoalCode` on
`pair scope code`, and `axiomTest` returns zero exactly when `checkAxiomCode` accepts, on
`pair scope (pair code goal)`. Optional results use `Encodable.encode`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.SchemaCode

open Nat.Partrec (Code)
open PartrecCode
open RuleCode (tagOf payloadOf tagged listMem)

/-- Zero exactly when `c` differs from every listed value. -/
def fresh (c : Code) : List Code → Code
  | [] => .zero
  | d :: ds => ifZero (call₂ dist c d) (.const 1) (fresh c ds)

/-- Zero exactly when every listed value is below `k` and the values are distinct. -/
def distinct (k : Code) : List Code → Code
  | [] => .zero
  | c :: cs => ifZero (call₂ sub k c) (.const 1) (ifZero (fresh c cs) (distinct k cs) (.const 1))

/-- The named node `32 * pair a b + t`. -/
def np (t : Nat) (a b : Code) : Code := tagged t (a.pair b)

def extC (x y z : Code) : Code := np 4 (np 8 z (np 5 (np 2 z x) (np 2 z y))) (np 1 x y)
def repC (x y z w p : Code) : Code :=
  np 4 (np 8 w (np 9 y (np 8 z (np 4 (np 8 y p) (np 1 z y)))))
    (np 9 y (np 8 z (np 5 (np 2 z y) (np 9 w (np 6 (np 2 w x) (np 8 y p))))))
def sepC (x y z p : Code) : Code := np 9 y (np 8 x (np 5 (np 2 x y) (np 6 (np 2 x z) p)))
def nulC (x y : Code) : Code := np 9 x (np 8 y (tagged 3 (np 2 y x)))
def powC (x y z w : Code) : Code :=
  np 9 y (np 8 z (np 4 (np 8 w (np 4 (np 2 w z) (np 2 w x))) (np 2 z y)))
def pairC (x y z w : Code) : Code := np 9 z (np 8 w (np 4 (np 7 (np 1 w x) (np 1 w y)) (np 2 w z)))
def unionC (x y z w : Code) : Code :=
  np 9 y (np 8 z (np 4 (np 9 w (np 6 (np 2 z w) (np 2 w x))) (np 2 z y)))
def regC (x y z : Code) : Code :=
  np 4 (np 9 y (np 2 y x)) (np 9 y (np 6 (np 2 y x) (np 8 z (np 4 (np 2 z y) (tagged 3 (np 2 z x))))))
def infC (x y z w : Code) : Code :=
  np 9 y (np 6 (np 2 x y) (np 8 z (np 4 (np 2 z y) (np 9 w (np 6 (np 2 z w) (np 2 w y))))))

/-- The stack of `k` absent images. -/
def noImages : Code := (listMap .zero).comp range

/-- Named analysis of a predicate with `k` absent images, as an encoded summary. -/
def analyze (k p : Code) : Code := NamedCode.summarize.comp (p.pair (noImages.comp k))

section Fields

def K : Code := .left
def T : Code := tagOf .right
def F : Code := payloadOf .right
def X : Code := Code.left.comp F
def F2 : Code := Code.right.comp F
def Y : Code := Code.left.comp F2
def Z1 : Code := Code.right.comp F2
def Z : Code := Code.left.comp Z1
def W : Code := Code.right.comp Z1
def W1 : Code := Code.left.comp W
def P : Code := Code.right.comp W

end Fields

def ok (c : Code) : Code := Code.succ.comp c
def is (k : Nat) : Code := call₂ dist T (.const k)
def names (s : Code) : Code := Code.left.comp (pred.comp s)

def schema : Code :=
  ifZero (is 1) (ifZero (distinct K [X, Y, Z1]) (ok (extC X Y Z1)) .zero) <|
  ifZero (is 2) (ifZero (distinct K [X, Y, Z, W1])
    (ifZero (analyze K P) .zero (ok (repC X Y Z W1 P))) .zero) <|
  ifZero (is 3) (ifZero (distinct K [X, Y, Z])
    (ifZero (analyze K W) .zero
      (ifZero (listMem.comp ((names (analyze K W)).pair Y)) .zero
        (ifZero (listMem.comp ((names (analyze K W)).pair Z)) .zero (ok (sepC X Y Z W))))) .zero) <|
  ifZero (is 4) (ifZero (distinct K [X, F2]) (ok (nulC X F2)) .zero) <|
  ifZero (is 5) (ifZero (distinct K [X, Y, Z, W]) (ok (powC X Y Z W)) .zero) <|
  ifZero (is 6) (ifZero (distinct K [X, Z, W]) (ifZero (distinct K [Y, Z, W])
    (ok (pairC X Y Z W)) .zero) .zero) <|
  ifZero (is 7) (ifZero (distinct K [X, Y, Z, W]) (ok (unionC X Y Z W)) .zero) <|
  ifZero (is 8) (ifZero (distinct K [X, Y, Z1]) (ok (regC X Y Z1)) .zero) <|
  ifZero (is 9) (ifZero (distinct K [X, Y, Z, W]) (ok (infC X Y Z W)) .zero) .zero

section Leaf

def AS : Code := .left
def AT : Code := tagOf .right
def AP : Code := payloadOf .right
def AK : Code := Code.left.comp AP
def AC : Code := Code.right.comp AP
def named : Code := schema.comp (AK.pair (Code.left.comp AC))
def assigned : Code := LeafCode.decodeAssignment.comp (AS.pair (AK.pair (Code.right.comp AC)))
def lowered : Code := NamedCode.summarize.comp ((pred.comp named).pair (pred.comp assigned))

/-- `axiomGoalCode` on `pair scope code`. -/
def axiomGoal : Code :=
  ifZero (call₂ dist AT (.const 1))
    (ifZero named .zero (ifZero assigned .zero (ifZero lowered .zero
      (Code.right.comp (pred.comp lowered)))))
    (ifZero (call₂ dist AT (.const 2)) (LeafCode.choiceGoal.comp (AS.pair AP)) .zero)

/-- Zero exactly when `checkAxiomCode` accepts, on `pair scope (pair code goal)`. -/
def axiomTest : Code :=
  ifZero (call₂ dist (axiomGoal.comp (Code.left.pair (Code.left.comp .right)))
      (Code.succ.comp (Code.right.comp .right))) .zero (.const 1)

end Leaf

end Silmaril.Computability.BusyBeaver.ZFC.SchemaCode
