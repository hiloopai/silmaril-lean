module

/-! # Closed exact bytes expressions

Octets are not Unicode code points. This fragment has no name reads or
method dispatch, and compares exact values unsigned and lexicographically.
-/

@[expose] public section
namespace Silmaril.Languages.Python.Core.Bytes

inductive Expr where
  | literal (contents : List UInt8)
  | concat (left right : Expr)
  deriving Repr

def Expr.eval : Expr → List UInt8
  | .literal contents => contents
  | .concat left right => left.eval ++ right.eval

inductive Comparison where
  | eq | ne | lt | le | gt | ge
  deriving Repr

def compareOctets : List UInt8 → List UInt8 → Ordering :=
  List.compareLex (fun left right => compare left.toNat right.toNat)

def Comparison.test (op : Comparison) (left right : List UInt8) : Bool :=
  let order := compareOctets left right
  match op with
  | .eq => order == .eq
  | .ne => order != .eq
  | .lt => order == .lt
  | .le => order != .gt
  | .gt => order == .gt
  | .ge => order != .lt

/-- Stop on the first false link. The right value of a successful link
becomes the left value of its successor without evaluating it again. -/
def chain (left : List UInt8) : List (Comparison × Expr) → Bool
  | [] => true
  | (op, right) :: rest =>
    let value := right.eval
    if op.test left value then chain value rest else false

structure Test where
  first : Expr
  op : Comparison
  second : Expr
  rest : List (Comparison × Expr)
  deriving Repr

def Test.eval (test : Test) : Bool :=
  chain test.first.eval ((test.op, test.second) :: test.rest)

end Silmaril.Languages.Python.Core.Bytes
