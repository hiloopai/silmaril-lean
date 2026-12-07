module

public import Mathlib.Computability.PartrecCode

/-! # Explicit numerical codes

These are concrete `Nat.Partrec.Code` terms, written as data. Their evaluation lemmas are in
the corresponding `Thms` module. Binary operations read a Mathlib pair `Nat.pair a b`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.PartrecCode

open Nat.Partrec (Code)

/-- Apply a code to the pair of two computed values. -/
def call₂ (f a b : Code) : Code := f.comp (a.pair b)

/-- Primitive recursion on the input itself, with argument zero. -/
def iterate (base step : Code) : Code := (Code.prec base step).comp (Code.zero.pair Code.id)

/-- The recursion value inside a `prec` step, which reads `pair a (pair y ih)`. -/
def recValue : Code := Code.right.comp .right

/-- The counter inside a `prec` step. -/
def recIndex : Code := Code.left.comp .right

def pred : Code := iterate .zero recIndex
def add : Code := .prec .id (Code.succ.comp recValue)
def sub : Code := .prec .id (pred.comp recValue)
def mul : Code := .prec .zero (call₂ add recValue .left)

/-- Zero exactly when the two components agree. -/
def dist : Code := call₂ add sub (sub.comp (Code.right.pair .left))

/-- One minus the input, truncated at zero. -/
def isZero : Code := call₂ sub (.const 1) .id

/-- Evaluate `yes` when `test` returns zero and `no` otherwise. -/
def ifZero (test yes no : Code) : Code :=
  (call₂ add (call₂ mul (yes.comp .left) (isZero.comp .right))
    (call₂ mul (no.comp .left) (isZero.comp (isZero.comp .right)))).comp (Code.id.pair test)

/-- Count remainder and quotient by `32` on `pair remainder quotient`. -/
def divModStep : Code :=
  ifZero (call₂ dist (Code.left.comp recValue) (.const 31))
    (Code.zero.pair (Code.succ.comp (Code.right.comp recValue)))
    ((Code.succ.comp (Code.left.comp recValue)).pair (Code.right.comp recValue))

/-- Return `pair (n % 32) (n / 32)`. -/
def divMod32 : Code := iterate (.const 0) divModStep

/-- Apply `Nat.unpair · |>.2` repeatedly. -/
def dropFn (stack : Nat) : Nat → Nat
  | 0 => stack
  | k + 1 => (dropFn stack k).unpair.2

/-- The stack of the values below `n`, newest first. -/
def stackFn (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.pair (f n) (stackFn f n)

/-- Apply `right` repeatedly, on input `pair stack k`. -/
def dropRight : Code := .prec .id (Code.right.comp recValue)

/-- Read the entry for `c` from a stack holding the values below `n`, newest first.
The input is `pair stack (pair n c)`. -/
def stackGet : Code :=
  Code.left.comp (call₂ dropRight .left
    (call₂ sub (pred.comp (Code.left.comp .right)) (Code.right.comp .right)))

/-- The stacks `pair (f (n - 1)) (... (pair (f 0) 0))` for course-of-values recursion.
The step code reads `pair n stack`. -/
def stackRec (step : Code) : Code :=
  iterate .zero ((step.comp (recIndex.pair recValue)).pair recValue)

/-- Course-of-values recursion: the value at `n` is the step applied to `pair n stack`. -/
def strongRec (step : Code) : Code := Code.left.comp ((stackRec step).comp .succ)

/-- A constant built from its binary digits, so the code has size logarithmic in `n`. -/
def binConst (n : Nat) : Code :=
  if h : n = 0 then .zero else
    have : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
    call₂ add ((call₂ add .id .id).comp (binConst (n / 2))) (.const (n % 2))
termination_by n

/-- Search on argument zero for the first input at which the test returns zero. -/
def searchZero (test : Code) : Code := .rfind' (test.comp .right)

end Silmaril.Computability.BusyBeaver.PartrecCode
