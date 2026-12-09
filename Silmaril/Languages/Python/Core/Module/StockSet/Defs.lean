module

public import Silmaril.Languages.Python.Core.Module.TupleDispatch.Defs

/-! # Exact stock Python set members -/

@[expose] public section

namespace Silmaril.Languages.Python.Core.Module.StockSet

/-- A stock hashable atom or a flat tuple of stock hashable atoms. -/
inductive Member where
  | atom (value : TupleDispatch.Element)
  | tuple (contents : List TupleDispatch.Element)
  deriving DecidableEq, Repr

def Member.equal : Member → Member → Bool
  | .atom left, .atom right => left.equal right
  | .tuple left, .tuple right => TupleDispatch.equalContents left right
  | _, _ => false

def equalContents (left right : List Member) : Bool :=
  left.all (fun member => right.any (member.equal ·)) &&
    right.all (fun member => left.any (member.equal ·))

inductive Algebra where
  | difference
  | intersection
  | union
  | symmetricDifference

def Algebra.symbol : Algebra → String
  | .difference => "-"
  | .intersection => "&"
  | .union => "|"
  | .symmetricDifference => "^"

structure AlgebraOperand where
  members : List Member
  view : Bool

/-- The payload list represents membership. For intersection CPython takes
representatives from the smaller operand. On a tie it takes the view in a
mixed pair, and the right operand for two views or two exact sets. -/
def Algebra.members (operator : Algebra) (left right : AlgebraOperand) : List Member :=
  let without (source other : List Member) := source.filter fun member => !other.any (member.equal ·)
  match operator with
  | .difference => without left.members right.members
  | .intersection =>
    let takeLeft := left.members.length < right.members.length ||
      (left.members.length == right.members.length && left.view && !right.view)
    let (source, other) := if takeLeft then (left, right) else (right, left)
    source.members.filter fun member => other.members.any (member.equal ·)
  | .union => left.members ++ right.members
  | .symmetricDifference => without left.members right.members ++ without right.members left.members

end Silmaril.Languages.Python.Core.Module.StockSet
