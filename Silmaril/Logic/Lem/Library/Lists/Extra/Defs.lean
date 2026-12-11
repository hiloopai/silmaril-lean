module

public import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # List_extra equations with the value of each failwith branch left open -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Extra
variable {α β : Type}

/-- These are equation models, never declarations of fresh Lem symbols.
Each `bad` is the result of failwith at the error message of that function. -/
def head (bad : α) : List α → α
  | [] => bad
  | x :: _ => x

def tail (bad : List α) : List α → List α
  | [] => bad
  | _ :: xs => xs

def last (bad : α) : List α → α
  | [] => bad
  | [x] => x
  | _ :: y :: ys => last bad (y :: ys)

def init (bad : List α) : List α → List α
  | [] => bad
  | [_] => []
  | x :: y :: ys => x :: init bad (y :: ys)

def nth (bad : α) (xs : List α) (n : Nat) : α := xs[n]?.getD bad

/-- On a mismatch, failure occurs *inside* the recursive calls. -/
def zipSameLength (bad : List (α × β)) : List α → List β → List (α × β)
  | x :: xs, y :: ys => (x, y) :: zipSameLength bad xs ys
  | [], [] => []
  | _, _ => bad

/-- HOL4 EL takes its index first and iterates TL before applying HD.
The equations leave the value of HD [] unspecified. -/
def el (hd : List α → α) : Nat → List α → α
  | 0, l => hd l
  | n+1, l => el hd n l.tail

end Silmaril.Logic.Lem.Library.Lists.Extra
