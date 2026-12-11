module

public import Silmaril.Logic.Temporal.TLA.SortConstraints.Defs

/-! # Sort constraints generated from scalar expressions

A small expression fragment, independent of the elaborator, whose positions take
one sort each from a type `α` of scalar sorts:

* `param i`: the `i`-th parameter of a definition, whose sort is unknown;
* `known sort`: a position whose sort the syntax fixes (a literal, a rigid typed
  identifier, a variable or a nullary scalar definition);
* `stop reason`: a position that cannot be sorted (outside the fragment, or a
  non-scalar value used as a scalar);
* operators with fixed operand and result sorts, equality, and a conditional;
* `after first rest`: `rest`, in a context that also requires `first` to be sorted.

`HasSort assignment e sort` is the reference judgment: the sorts of `e`'s positions
when parameter `i` has sort `assignment[i]`. `generate` walks `e` once and emits
`SortConstraints` constraints. `Thms.lean` proves that, for every assignment that
covers `e`'s parameters, the constraints hold exactly when `e` has a sort, and that
`generate` stops only on expressions with no sort under any assignment.

The TLA+ elaborator projects its scalar positions to this fragment (see
`docs/projects/logic/tla-elaborator.md`, "Parameter sorts").
-/

public section

namespace Silmaril.Logic.Temporal.TLA.SortInference

open SortConstraints (Constraint)

/-- Why generation stops: the expression leaves the fragment, or it cannot be sorted. -/
inductive Stop where
  | outside
  | conflict
  deriving DecidableEq, Repr

/-- What the syntax determines about the sort of a position. -/
inductive SortTerm (α : Type) where
  | known (sort : α)
  | param (index : Nat)
  deriving DecidableEq, Repr

/-- The sort a term denotes under an assignment of sorts to parameters. -/
@[expose] def SortTerm.eval {α : Type} (assignment : List α) : SortTerm α → Option α
  | .known sort => some sort
  | .param index => assignment[index]?

/-- Scalar expressions, with sorts already resolved for names. -/
inductive Expr (α : Type) where
  | param (index : Nat)
  | known (sort : α)
  | stop (reason : Stop)
  /-- An operator whose argument has sort `operand`. -/
  | unary (operand result : α) (arg : Expr α)
  /-- An operator whose arguments both have sort `operand`. -/
  | binary (operand result : α) (left right : Expr α)
  /-- Equality: both sides have the same sort. -/
  | eq (result : α) (left right : Expr α)
  /-- A conditional with a test of sort `test`; both branches have its sort. -/
  | ite (test : α) (condition yes no : Expr α)
  /-- The sort of `rest`, where `first` must also have some sort. -/
  | after (first rest : Expr α)
  deriving DecidableEq, Repr

variable {α : Type}

/-- The reference judgment: under `assignment`, `e` has sort `sort`. `stop` has no rule. -/
inductive HasSort (assignment : List α) : Expr α → α → Prop
  | param {index : Nat} {sort : α} : assignment[index]? = some sort → HasSort assignment (.param index) sort
  | known {sort : α} : HasSort assignment (.known sort) sort
  | unary {operand result : α} {arg : Expr α} :
    HasSort assignment arg operand → HasSort assignment (.unary operand result arg) result
  | binary {operand result : α} {left right : Expr α} :
    HasSort assignment left operand → HasSort assignment right operand →
      HasSort assignment (.binary operand result left right) result
  | eq {result sort : α} {left right : Expr α} :
    HasSort assignment left sort → HasSort assignment right sort →
      HasSort assignment (.eq result left right) result
  | ite {test sort : α} {condition yes no : Expr α} :
    HasSort assignment condition test → HasSort assignment yes sort → HasSort assignment no sort →
      HasSort assignment (.ite test condition yes no) sort
  | after {sort other : α} {first rest : Expr α} :
    HasSort assignment first other → HasSort assignment rest sort →
      HasSort assignment (.after first rest) sort

/-- Every parameter of `e` is below `n`. -/
@[expose] def Expr.Scoped (n : Nat) : Expr α → Prop
  | .param index => index < n
  | .known _ | .stop _ => True
  | .unary _ _ arg => arg.Scoped n
  | .binary _ _ left right | .eq _ left right | .after left right => left.Scoped n ∧ right.Scoped n
  | .ite _ condition yes no => condition.Scoped n ∧ yes.Scoped n ∧ no.Scoped n

variable [DecidableEq α]

/-- Generation accumulates constraints, newest first. -/
abbrev Gen (α : Type) := StateT (List (Constraint α)) (Except Stop)

/-- Require two positions to have the same sort. -/
@[expose] def SortTerm.unify : SortTerm α → SortTerm α → Gen α Unit
  | .known a, .known b => if a = b then pure () else throw .conflict
  | .known a, .param i | .param i, .known a => modify (.fixed i a :: ·)
  | .param i, .param j => modify (.same i j :: ·)

/-- Require a position to have `sort`. -/
@[expose] def SortTerm.expect (term : SortTerm α) (sort : α) : Gen α Unit :=
  term.unify (.known sort)

/-- One left-to-right pass: constraints for `e`, and what is known of its sort. -/
@[expose] def generate : Expr α → Gen α (SortTerm α)
  | .param index => pure (.param index)
  | .known sort => pure (.known sort)
  | .stop reason => throw reason
  | .unary operand result arg => do
    (← generate arg).expect operand
    pure (.known result)
  | .binary operand result left right => do
    let l ← generate left
    let r ← generate right
    l.expect operand
    r.expect operand
    pure (.known result)
  | .eq result left right => do
    let l ← generate left
    let r ← generate right
    l.unify r
    pure (.known result)
  | .ite test condition yes no => do
    (← generate condition).expect test
    let y ← generate yes
    y.unify (← generate no)
    pure y
  | .after first rest => do
    let _ ← generate first
    generate rest

/-- The constraints of `e` alone, with the term for its sort. -/
@[expose] def constraints (e : Expr α) : Except Stop (SortTerm α × List (Constraint α)) :=
  (generate e).run []

/-- An assignment of sorts from `all` to `n` parameters under which `e` has a sort,
found by `SortConstraints.solve`; `none` if generation stops or none exists. -/
@[expose] def solveExpr (all : List α) (n : Nat) (e : Expr α) : Option (List α) :=
  match constraints e with
  | .ok (_, cs) => SortConstraints.solve all n cs
  | .error _ => none

end Silmaril.Logic.Temporal.TLA.SortInference
