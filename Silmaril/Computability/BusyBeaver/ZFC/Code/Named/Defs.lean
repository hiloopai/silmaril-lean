module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Rules.Defs

/-! # An explicit code for named-formula analysis

Queries are `pair code (encList images)`, where an image is `Encodable.encode` of an
`Option Nat`. Binders rebind a name, so the code uses `treeRec`. A summary
`some (names, scoped)` is encoded as `pair (encList names) (encode scoped) + 1`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.NamedCode

open Nat.Partrec (Code)
open PartrecCode
open RuleCode (tagOf payloadOf tagged)

/-- Encode a named summary. -/
def encSummary : Option (List Nat × Option Nat) → Nat
  | none => 0
  | some (names, lowered) => Nat.pair (encList names) (Encodable.encode lowered) + 1

def query : Code := .left
def formula : Code := Code.left.comp query
def images : Code := Code.right.comp query
def stack : Code := .right
def tag : Code := tagOf formula
def payload : Code := payloadOf formula
def first : Code := Code.left.comp payload
def second : Code := Code.right.comp payload
def tagIs (k : Nat) : Code := call₂ dist tag (.const k)

/-- Fold step on `pair entry (pair (pair name index) reversed)`: shift present images and
bind `name` to the new variable zero. -/
def bindStep : Code :=
  let name := Code.left.comp (Code.left.comp .right)
  let index := Code.right.comp (Code.left.comp .right)
  let rev := Code.right.comp .right
  (name.pair (Code.succ.comp index)).pair
    (cons (ifZero (call₂ dist index name) (.const 1)
      (ifZero .left .zero (Code.succ.comp .left))) rev)

/-- `bindAssignment`, on `pair (encList images) name`. -/
def bindImages : Code :=
  listReverse.comp (Code.right.comp ((listFold bindStep).comp
    (Code.left.pair ((Code.right.pair .zero).pair .zero))))

def evalItem (c : Code) : Code := call₂ add c c
def combineItem : Code := Code.succ.comp (evalItem query)

def unaryPush : Code := cons (evalItem (payload.pair images)) (cons combineItem stack)
def binaryPush : Code :=
  cons (evalItem (first.pair images)) (cons (evalItem (second.pair images)) (cons combineItem stack))
def binderPush : Code :=
  cons (evalItem (second.pair (bindImages.comp (images.pair first)))) (cons combineItem stack)

def expand : Code :=
  ifZero (tagIs 3) unaryPush <| ifZero (tagIs 4) binaryPush <| ifZero (tagIs 5) binaryPush <|
  ifZero (tagIs 6) binaryPush <| ifZero (tagIs 7) binaryPush <| ifZero (tagIs 8) binderPush <|
  ifZero (tagIs 9) binderPush (cons combineItem stack)

/-- `encode (some (32 * (p - 1) + tag + 1))` style nodes on encoded options. -/
def node₁ (t : Code) (a : Code) : Code :=
  ifZero a .zero (Code.succ.comp (call₂ add (call₂ mul (.const 32) (pred.comp a)) t))
def node₂ (t : Code) (a b : Code) : Code :=
  ifZero a .zero (ifZero b .zero
    (Code.succ.comp (call₂ add (call₂ mul (.const 32) ((pred.comp a).pair (pred.comp b))) t)))

def length : Code := listLength.comp images
def image (i : Code) : Code := pred.comp (listGet.comp (images.pair i))

def atomResult : Code :=
  cons (ifZero (call₂ sub length first) .zero (ifZero (call₂ sub length second) .zero
    (Code.succ.comp ((cons first (cons second .zero)).pair
      (node₂ (Code.succ.comp tag) (image first) (image second)))))) stack

def unaryResult : Code :=
  let c := head.comp stack
  cons (ifZero c .zero (Code.succ.comp ((Code.left.comp (pred.comp c)).pair
    (node₁ (.const 4) (Code.right.comp (pred.comp c)))))) (tail.comp stack)

def binaryResult : Code :=
  let b := head.comp stack
  let a := head.comp (tail.comp stack)
  cons (ifZero a .zero (ifZero b .zero (Code.succ.comp
    ((listAppend.comp ((Code.left.comp (pred.comp a)).pair (Code.left.comp (pred.comp b)))).pair
      (node₂ (Code.succ.comp tag) (Code.right.comp (pred.comp a)) (Code.right.comp (pred.comp b)))))))
    (tail.comp (tail.comp stack))

def binderResult : Code :=
  let c := head.comp stack
  cons (ifZero (call₂ sub length first) .zero (ifZero c .zero (Code.succ.comp
    ((listAppend.comp ((Code.left.comp (pred.comp c)).pair (cons first .zero))).pair
      (node₁ (Code.succ.comp tag) (Code.right.comp (pred.comp c))))))) (tail.comp stack)

def combine : Code :=
  ifZero (tagIs 1) atomResult <| ifZero (tagIs 2) atomResult <| ifZero (tagIs 3) unaryResult <|
  ifZero (tagIs 4) binaryResult <| ifZero (tagIs 5) binaryResult <| ifZero (tagIs 6) binaryResult <|
  ifZero (tagIs 7) binaryResult <| ifZero (tagIs 8) binderResult <| ifZero (tagIs 9) binderResult <|
  cons .zero stack

/-- Named analysis on `pair code (encList images)`. -/
def summarize : Code := treeRec expand combine

end Silmaril.Computability.BusyBeaver.ZFC.NamedCode
