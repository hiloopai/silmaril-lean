module

public import Silmaril.Semantics.SQLite.Relational.Arithmetic.Defs

/-!
# Arithmetic conformance domains and predicates

Domain predicates and conformance definitions for SQLite arithmetic
evaluation, shaped on the core's `Expr.evalChecked` / `Expr.evalSqlite`
and `Expr.noOverflow` without introducing a second evaluator.

The generic conformance framework (`Soundness`, `Completeness`,
`Agreement`, `DetSoundness`) is defined separately in a generic
slice that targets `main` without depending on arithmetic types.
This module provides only the **arithmetic-specific** instantiations.

## Domains

- `NonOverflowDomain`: expressions satisfying `Expr.noOverflow`—the
  domain where `eval_agree_of_noOverflow` guarantees mode agreement.

- `AllArithDomain`: all expressions (unrestricted).

- `OverflowDomain`: expressions where checked mode specifically rejects
  with `.overflow`—the conformance gap.

## Predicates

- `NonOverflowAgreement`: `evalChecked = evalSqlite` on `NonOverflowDomain`.
  Follows directly from the core's `eval_agree_of_noOverflow`.

- `AllArithSoundness`: when checked accepts, sqlite agrees (value level).

- `AllArithCompleteness`: for every expression, checked produces a value
  that matches sqlite. This is expected to fail at the overflow boundary.

## Design notes

No second reference evaluator is defined. All evaluation goes through the
core's `Expr.evalChecked` and `Expr.evalSqlite` with parameterized
`RealOps` and `FunEnv`. The `EvalResult.toSql?` observation pattern
follows the core's interface comment.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Conformance

open Silmaril.SQLite.Relational.Arithmetic

-- ============================================================
-- § 1. Arithmetic domains
-- ============================================================

/-- An expression where no intermediate integer computation overflows.
This is exactly `Expr.noOverflow` from the arithmetic core—the domain
where checked mode and SQLite mode agree (by `eval_agree_of_noOverflow`). -/
def NonOverflowDomain (ops : RealOps) (env : FunEnv) :
    Expr → Prop :=
  fun expr => expr.noOverflow ops env

/-- All expressions (the full arithmetic domain). -/
def AllArithDomain : Expr → Prop :=
  fun _ => True

/-- Expressions where the checked evaluator rejects specifically due to
overflow. These are the expressions in the conformance gap: checked mode
says "overflow", SQLite mode produces a real-valued result. -/
def OverflowDomain (ops : RealOps) (env : FunEnv) :
    Expr → Prop :=
  fun expr => expr.evalChecked ops env = .error .overflow

-- ============================================================
-- § 2. Mode agreement predicate
-- ============================================================

/-- Agreement on the non-overflow domain: `evalChecked` and `evalSqlite`
produce the same `EvalResult`. This is the core content of
`eval_agree_of_noOverflow`, stated as a predicate for downstream use. -/
def NonOverflowAgreement (ops : RealOps) (env : FunEnv) : Prop :=
  ∀ expr, NonOverflowDomain ops env expr →
    expr.evalChecked ops env = expr.evalSqlite ops env

-- ============================================================
-- § 3. Full-domain soundness and completeness
-- ============================================================

/-- Soundness on the full domain at the value level: when the checked
evaluator accepts an input (produces a value, not an error), the SQLite
evaluator produces the same value. -/
def AllArithSoundness (ops : RealOps) (env : FunEnv) : Prop :=
  ∀ (expr : Expr) (v : NumericValue),
    expr.evalChecked ops env = .value v → expr.evalSqlite ops env = .value v

/-- Completeness on the full domain: for every expression, the checked
evaluator produces a value that agrees with the SQLite evaluator.
This is expected to fail because the checked evaluator rejects overflow
inputs where SQLite mode succeeds with a real promotion. -/
def AllArithCompleteness (ops : RealOps) (env : FunEnv) : Prop :=
  ∀ (expr : Expr),
    ∃ v, expr.evalChecked ops env = .value v ∧
         expr.evalSqlite ops env = .value v

-- ============================================================
-- § 4. Source-of-failure classification
-- ============================================================

/-- Classify the source of an arithmetic error: either overflow
(a conformance gap from missing real promotion), a type error
(non-numeric operand), division by zero (both evaluators agree
on the error), or unknown function. -/
inductive FailureSource where
  | overflow
  | typeError
  | divisionByZero
  | unknownFunction (name : String) (arity : Nat)
  deriving DecidableEq

/-- Classify an arithmetic error into its failure source. -/
def classifyFailure : ArithError → FailureSource
  | .overflow => .overflow
  | .typeError => .typeError
  | .divisionByZero => .divisionByZero
  | .unknownFunction name arity => .unknownFunction name arity

end Silmaril.SQLite.Relational.Conformance
