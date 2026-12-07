module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs

/-! # Explicit recursion with changing arguments

A stack machine evaluates a recursion whose calls may change every argument. Items on the
work stack are `2 * q` (evaluate `q`) and `2 * q + 1` (combine the results for `q`). The
caller supplies two codes on encoded stacks: `expand` pushes the child items and the
combine item, and `combine` pops the child results and pushes the result. The machine runs
the step until the work stack is empty, finding that time by minimization.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

/-- Stacks of numbers, newest first, in Mathlib's list code. -/
def encList : List Nat → Nat
  | [] => 0
  | a :: l => Nat.pair a (encList l) + 1

/-- Read a stack code. -/
def decList (n : Nat) : List Nat :=
  if h : n = 0 then [] else
    have : (n - 1).unpair.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
    (n - 1).unpair.1 :: decList (n - 1).unpair.2
termination_by n

/-- Encode an optional stack: zero for `none`, one more than the stack code otherwise. -/
def encOptList : Option (List Nat) → Nat
  | none => 0
  | some l => encList l + 1

/-- Push a value on an encoded stack. -/
def cons (a l : Code) : Code := Code.succ.comp (a.pair l)

/-- The top of an encoded stack, or zero for the empty stack. -/
def head : Code := Code.left.comp pred

/-- The stack below the top, or the empty stack. -/
def tail : Code := Code.right.comp pred

/-- Drop entries, on input `pair (encList l) i`. -/
def listDrop : Code := .prec .id (tail.comp recValue)

/-- `Encodable.encode l[i]?`, on input `pair (encList l) i`. -/
def listGet : Code :=
  ifZero listDrop .zero (Code.succ.comp (head.comp listDrop))

/-- Add one to every entry of an encoded stack. -/
def listMapSucc : Code :=
  strongRec (ifZero .left .zero (cons (Code.succ.comp (head.comp .left))
    (stackGet.comp (Code.right.pair (Code.left.pair (tail.comp .left))))))

/-- One fold step on `pair rest acc`: stop on the empty stack, otherwise apply the step code
to `pair entry acc`. The input of the `prec` step is `pair x (pair i state)`. -/
def listFoldStep (step : Code) : Code :=
  ifZero (Code.left.comp recValue) recValue
    ((tail.comp (Code.left.comp recValue)).pair
      (step.comp ((head.comp (Code.left.comp recValue)).pair (Code.right.comp recValue))))

/-- Left fold over an encoded stack, on input `pair (encList l) acc`. The step code reads
`pair entry acc`. The stack code bounds the number of rounds. -/
def listFold (step : Code) : Code :=
  Code.right.comp ((Code.prec .id (listFoldStep step)).comp (Code.id.pair .left))

/-- Reverse an encoded stack. -/
def listReverse : Code := (listFold (cons .left .right)).comp (Code.id.pair .zero)

/-- Apply a code to every entry, on an encoded stack. -/
def listMap (f : Code) : Code :=
  listReverse.comp (Code.right.comp ((listFold (Code.left.comp .right |>.pair
      (cons (f.comp .left) (Code.right.comp .right)))).comp
    (Code.id.pair (Code.zero.pair .zero))))

/-- The length of an encoded stack. -/
def listLength : Code := (listFold (Code.succ.comp .right)).comp (Code.id.pair .zero)

/-- Append two encoded stacks, on input `pair (encList a) (encList b)`. -/
def listAppend : Code := (listFold (cons .left .right)).comp ((listReverse.comp .left).pair .right)

/-- One when the first `k` entries all equal one, on input `pair (encList l) k`.
Missing entries read as zero. -/
def prefixOnes : Code :=
  Code.right.comp ((Code.prec (Code.id.pair (.const 1))
    ((tail.comp (Code.left.comp recValue)).pair
      (call₂ mul (Code.right.comp recValue)
        (isZero.comp (call₂ dist (head.comp (Code.left.comp recValue)) (.const 1)))))).comp
    (Code.left.pair .right))

/-- The stack `[n, n - 1, ..., 1]`. -/
def revSuccRange : Code := iterate .zero (cons (Code.succ.comp recIndex) recValue)

/-- The stack `[1, ..., n]`. -/
def succRange : Code := listReverse.comp revSuccRange

/-- The stack `[n - 1, ..., 0]`. -/
def revRange : Code := iterate .zero (cons recIndex recValue)

/-- The stack `[0, ..., n - 1]`. -/
def range : Code := listReverse.comp revRange

/-- One machine step on pending items and finished values. An empty work stack is final. -/
def treeStep (expand combine : Nat → List Nat → List Nat) : List Nat × List Nat → List Nat × List Nat
  | ([], vals) => ([], vals)
  | (item :: work, vals) =>
    if item % 2 = 0 then (expand (item / 2) work, vals) else (work, combine (item / 2) vals)

/-- Push the child items and the combine item. -/
def treeExpand (kids : Nat → List Nat) (q : Nat) (work : List Nat) : List Nat :=
  (kids q).map (2 * ·) ++ (2 * q + 1) :: work

/-- Pop the child results, oldest first, and push the combined result. -/
def treeCombine (kids : Nat → List Nat) (comb : Nat → List Nat → Nat) (q : Nat) (vals : List Nat) : List Nat :=
  comb q ((vals.take (kids q).length).reverse) :: vals.drop (kids q).length

/-- Return `pair (n % 2) (n / 2)`. -/
def divMod2 : Code :=
  iterate (.const 0)
    (ifZero (call₂ dist (Code.left.comp recValue) (.const 1))
      (Code.zero.pair (Code.succ.comp (Code.right.comp recValue)))
      ((Code.succ.comp (Code.left.comp recValue)).pair (Code.right.comp recValue)))

/-- The step on `pair (encList work) (encList vals)`. The supplied codes read
`pair q (encList work)` and `pair q (encList vals)`. -/
def treeStepCode (expand combine : Code) : Code :=
  let work := Code.left
  let item := Code.left.comp (pred.comp work)
  let rest := Code.right.comp (pred.comp work)
  let parity := Code.left.comp (divMod2.comp item)
  let half := Code.right.comp (divMod2.comp item)
  ifZero work .id
    (ifZero parity ((expand.comp (half.pair rest)).pair .right)
      (rest.pair (combine.comp (half.pair .right))))

/-- Run the step `t` times from the configuration for `q`, on input `pair q t`. -/
def treeRunCode (expand combine : Code) : Code :=
  .prec ((Code.succ.comp ((call₂ add Code.id Code.id).pair .zero)).pair .zero)
    ((treeStepCode expand combine).comp recValue)

/-- Evaluate the recursion at `q`: find a time with an empty work stack and read the top value. -/
def treeRec (expand combine : Code) : Code :=
  let run := treeRunCode expand combine
  let time := Code.rfind' (Code.left.comp run)
  Code.left.comp (pred.comp (Code.right.comp (run.comp (Code.id.pair (time.comp
    (Code.id.pair .zero))))))

end Silmaril.Computability.BusyBeaver.PartrecCode
