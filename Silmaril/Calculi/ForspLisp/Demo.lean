module

public import Silmaril.Calculi.ForspLisp.Source
public import Silmaril.Calculi.ForspLisp.Profiles

/-! # Reading Lisp programs as data and running the fixed Forsp interpreter -/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp

/-- Whole signed decimal tokens denote unbounded integers. -/
def atom (s : String) : Datum :=
  let (neg, digits) := ForspSyntax.Number.sign s.toList
  if !digits.isEmpty && digits.all Char.isDigit then
    let n := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    .num (if neg then -(Int.ofNat n) else Int.ofNat n)
  else .sym s

/-- Fold sibling ticks into Lisp's nested `(quote ...)`. No name resolution,
special-form classification, or code generation takes place in the reader. -/
def readForms : ForspSyntax.Forms → Except String (List Datum)
  | .nil => .ok []
  | .list body rest => do return .list (← readForms body) :: (← readForms rest)
  | .leaf (.scalar .plain s) rest => do return atom s :: (← readForms rest)
  | .leaf .tick rest => do
    let d :: ds ← readForms rest | throw "missing quoted datum"
    return .list [.sym "quote", d] :: ds
  | .leaf _ _ => .error "unsupported token"

/-- Read exactly one S-expression. The guest has no string syntax. -/
def read (text : String) : Except String Datum := do
  let forms ← (ForspSyntax.parse { macros := .quoteOnly } text).mapError reprStr
  let [e] ← readForms forms | throw "expected one S-expression"
  return e

/-- Read both languages and run the Forsp source with a quoted Lisp input.
Reader and host failures are distinct from the guest's `State.error`. -/
def evalText (p : Profile) (n : Nat) (text : String) : Except String State := do
  let e ← read text
  let .ok [code] := Host.readSource | throw "unexpected interpreter source"
  let result := Forsp.run Host.rules (Host.handler p) (Host.budget n) (Host.load n e code)
  let some s := Host.observe result | throw "no host observation"
  return s

namespace Demo

def factorial : String := "((rec fact (n) (if (= n 0) 1 (* n (fact (- n 1))))) 5)"

/-- The inner binding of `x` must not affect the free `x` in `f`. -/
def capture : String := "
  ((lambda (x)
     ((lambda (f) ((lambda (x) (f 0)) 99))
      (lambda (unused) x)))
   7)"

/-- A recursive list program shared by both profiles. -/
def copy : String := "
  ((rec copy (xs) (if xs (cons (car xs) (copy (cdr xs))) ()))
   '(a (b 2) c))"

def spin : String := "((rec loop (x) (loop x)) 0)"

end Demo
end Silmaril.Calculi.ForspLisp
