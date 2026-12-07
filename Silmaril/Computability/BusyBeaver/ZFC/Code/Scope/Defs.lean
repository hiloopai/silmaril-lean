module

public import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Defs

/-! # An explicit code for the least scope of a raw formula code

The code follows `requiredScope` by course-of-values recursion. Each step reads
`pair code stack`, where the stack holds the encoded results for all smaller codes. The
result is `Encodable.encode` of an `Option Nat`: zero for malformed syntax and `k + 1`
for least scope `k`.
-/

@[expose] public section

namespace Silmaril.Computability.BusyBeaver.ZFC.ScopeCode

open Nat.Partrec (Code)
open PartrecCode

def tag : Code := Code.left.comp (divMod32.comp .left)
def payload : Code := Code.right.comp (divMod32.comp .left)
def first : Code := Code.left.comp payload
def second : Code := Code.right.comp payload

/-- Zero exactly when the tag is `k`. -/
def tagIs (k : Nat) : Code := call₂ dist tag (.const k)

def maxOf (a b : Code) : Code := call₂ add a (call₂ sub b a)

/-- The stored result for a child code, or zero when the child is not smaller. -/
def child (c : Code) : Code :=
  ifZero (call₂ sub .left c) .zero (stackGet.comp (Code.right.pair (Code.left.pair c)))

def botCase : Code := ifZero payload (.const 1) .zero
def atomCase : Code := Code.succ.comp (Code.succ.comp (maxOf first second))
def unaryCase : Code := child payload
def binaryCase : Code :=
  ifZero (child first) .zero (ifZero (child second) .zero (maxOf (child first) (child second)))
def binderCase : Code :=
  ifZero (child payload) .zero
    (ifZero (pred.comp (child payload)) (.const 1) (pred.comp (child payload)))

def step : Code :=
  ifZero (tagIs 1) botCase <| ifZero (tagIs 2) atomCase <| ifZero (tagIs 3) atomCase <|
  ifZero (tagIs 4) unaryCase <| ifZero (tagIs 5) binaryCase <| ifZero (tagIs 6) binaryCase <|
  ifZero (tagIs 7) binaryCase <| ifZero (tagIs 8) binaryCase <| ifZero (tagIs 9) binderCase <|
  ifZero (tagIs 10) binderCase .zero

/-- The encoded least scope of a raw formula code. -/
def requiredScope : Code := strongRec step

/-- On `pair scope code`, zero exactly when the formula code is well scoped. -/
def wellScoped : Code :=
  ifZero (requiredScope.comp .right) (.const 1)
    (ifZero (call₂ sub (requiredScope.comp .right) (Code.succ.comp .left)) .zero (.const 1))

end Silmaril.Computability.BusyBeaver.ZFC.ScopeCode
