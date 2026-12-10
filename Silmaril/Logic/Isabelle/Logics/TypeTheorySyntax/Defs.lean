module

public import Silmaril.Logic.Consequence.Derivation.Thms

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics

/-- Structural quotations for the two type theories. Leaves are constructor
tags or de Bruijn indices. Forks preserve argument and telescope order. -/
inductive Quote where
  | atom (n : Nat)
  | fork (left right : Quote)
  deriving DecidableEq, Repr

namespace Quote

def list {α : Type} (q : α → Quote) : List α → Quote
  | [] => .atom 0
  | x :: xs => .fork (q x) (list q xs)

/-- Prefix a small natural to a bit stream, least significant bit first. -/
def unary : Nat → Nat → Nat
  | 0, s => 2 * s
  | n + 1, s => 2 * unary n s + 1

/-- A self-delimiting prefix code. Binary length grows linearly in the tree
size and the sum of the leaf labels, even for deeply nested applications. -/
def pack : Quote → Nat → Nat
  | .atom n, s => 2 * unary n s
  | .fork l r, s => 2 * pack l (pack r s) + 1

end Quote
end Silmaril.Logic.Isabelle.Logics
