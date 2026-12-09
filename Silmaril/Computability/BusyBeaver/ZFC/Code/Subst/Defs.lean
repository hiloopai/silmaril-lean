module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Tree.Defs

/-! # An explicit code for substitution on raw formula codes

Queries are `pair code (encList images)`. Binders change the images, so the code uses the
stack-machine recursion `treeRec`. Results are `Encodable.encode` of an `Option Nat`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.SubstCode

open Nat.Partrec (Code)
open PartrecCode

/-- The query, the formula code and the encoded images, read from `pair query stack`. -/
def query : Code := .left
def formula : Code := Code.left.comp query
def images : Code := Code.right.comp query
def stack : Code := .right

def tag : Code := Code.left.comp (divMod32.comp formula)
def payload : Code := Code.right.comp (divMod32.comp formula)
def first : Code := Code.left.comp payload
def second : Code := Code.right.comp payload
def tagIs (k : Nat) : Code := call₂ dist tag (.const k)

/-- The work item `2 * c`. -/
def evalItem (c : Code) : Code := call₂ add c c

/-- The work item `2 * query + 1`. -/
def combineItem : Code := Code.succ.comp (evalItem query)

def unaryPush : Code := cons (evalItem (payload.pair images)) (cons combineItem stack)
def binaryPush : Code :=
  cons (evalItem (first.pair images)) (cons (evalItem (second.pair images)) (cons combineItem stack))
def binderPush : Code :=
  cons (evalItem (payload.pair (cons .zero (listMapSucc.comp images)))) (cons combineItem stack)

def expand : Code :=
  ifZero (tagIs 4) unaryPush <| ifZero (tagIs 5) binaryPush <| ifZero (tagIs 6) binaryPush <|
  ifZero (tagIs 7) binaryPush <| ifZero (tagIs 8) binaryPush <| ifZero (tagIs 9) binderPush <|
  ifZero (tagIs 10) binderPush (cons combineItem stack)

/-- `32 * payload + tag + 1` for the encoded result `some (32 * payload + tag)`. -/
def node (p : Code) : Code := Code.succ.comp (call₂ add (call₂ mul (.const 32) p) tag)

/-- Combine two encoded options into an encoded node. -/
def node₂ (a b : Code) : Code :=
  ifZero a .zero (ifZero b .zero (node ((pred.comp a).pair (pred.comp b))))

/-- Map an encoded option to an encoded node. -/
def node₁ (a : Code) : Code := ifZero a .zero (node (pred.comp a))

def botResult : Code := cons (ifZero payload (Code.succ.comp formula) .zero) stack
def atomResult : Code :=
  cons (node₂ (listGet.comp (images.pair first)) (listGet.comp (images.pair second))) stack
def unaryResult : Code := cons (node₁ (head.comp stack)) (tail.comp stack)
def binaryResult : Code :=
  cons (node₂ (head.comp (tail.comp stack)) (head.comp stack)) (tail.comp (tail.comp stack))

def combine : Code :=
  ifZero (tagIs 1) botResult <| ifZero (tagIs 2) atomResult <| ifZero (tagIs 3) atomResult <|
  ifZero (tagIs 4) unaryResult <| ifZero (tagIs 5) binaryResult <| ifZero (tagIs 6) binaryResult <|
  ifZero (tagIs 7) binaryResult <| ifZero (tagIs 8) binaryResult <| ifZero (tagIs 9) unaryResult <|
  ifZero (tagIs 10) unaryResult (cons .zero stack)

/-- Substitution on `pair code (encList images)`. -/
def subst : Code := treeRec expand combine

/-- Weakening on `pair scope code`. -/
def weaken : Code := subst.comp (Code.right.pair (succRange.comp .left))

/-- Instantiation on `pair scope (pair index body)`. -/
def instantiate : Code :=
  ifZero (call₂ sub .left (Code.left.comp .right)) .zero
    (subst.comp ((Code.right.comp .right).pair
      (cons (Code.left.comp .right) (range.comp .left))))

/-- Fold step on `pair code (pair scope acc)`, where `acc` encodes an optional stack. -/
def weakenContextStep : Code :=
  let scope := Code.left.comp .right
  let acc := Code.right.comp .right
  let w := weaken.comp (scope.pair .left)
  ifZero acc .right
    (scope.pair (ifZero w .zero (Code.succ.comp (cons (pred.comp w) (pred.comp acc)))))

/-- Weaken every hypothesis on `pair scope (encList context)`, giving an optional stack. -/
def weakenContext : Code :=
  Code.right.comp ((listFold weakenContextStep).comp
    ((listReverse.comp .right).pair (Code.left.pair (.const 1))))

end Silmaril.Computability.BusyBeaver.ZFC.SubstCode
