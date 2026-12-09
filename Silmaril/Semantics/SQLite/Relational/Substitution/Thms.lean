module

public import Silmaril.Semantics.SQLite.Relational.Substitution.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Substitution.Laws

/-!
# Close/eval value law for the tiny SQLite fragment

## The witnessed close/eval law

The main result is `eval_close_eq_evalParameterized`:

  `∀ env row e, (e.close env).eval row = e.evalParameterized env row`

This is a *witnessed value law* for parameter binding (Lit-map), not a
general symbolic substitution theorem. It says: closing a parameterized
expression by replacing each parameter with a scalar `SqlValue` literal
and then evaluating the result against a row is identical to evaluating
the parameterized expression directly with the same scalar bindings and
the same row.

At the statement level this becomes:

  `∀ env db stmt, (stmt.close env).eval db = stmt.evalParameterized env db`

### Frame assumptions

- **Snapshot isolation:** the database/row is not modified between binding and
  evaluation. Both sides see the same `row`/`db`.
- **No side effects in the evaluator:** this fragment has no user-defined
  functions, no volatile built-ins, no nondeterministic callbacks.
- **Value semantics:** `close` replaces parameters with `SqlValue` literals,
  not with arbitrary expressions.

### Closed value literals ≠ SQL tokens

`LitValue` in the AST is a typed semantic value, not a rendered SQL token.
Quoting, coercion, affinity (e.g., text quoting, real-to-text, BLOB hex)
are display/serialization concerns not modeled here.

### Disjoint binding domains

SQL column variables (`ColumnRef`) and parameter placeholders (`Param`) are
disjoint constructors. Substitution acts only on `Param`. It never reaches
into identifiers, function names, collation names, or table names.

### Binding, not symbolic substitution

This module models ordinary SQLite parameter binding: each `param` is replaced
by a scalar `SqlValue` literal (a Lit-map). It is *not* an expression
substitution API for replacing parameters by column-dependent or compound
expressions. The `rename` operation renames parameter identities; it does not
introduce column references or subexpressions. The functor laws and
rename-eval commutation hold for this Lit-map discipline and do not extend to
arbitrary expression splicing.
-/

public section
namespace Silmaril.SQLite.Relational.Substitution

-- ============================================================
-- § 1. Rename is functorial
-- ============================================================

/-- Renaming by the identity function is the identity on expressions. -/
theorem Expr.rename_id {P : Type} (e : Expr P) : e.rename id = e :=
  Proofs.rename_id_proof e

/-- Renaming composes: `rename g ∘ rename f = rename (g ∘ f)`. -/
theorem Expr.rename_comp {P Q R : Type} (f : P → Q) (g : Q → R) (e : Expr P) :
    (e.rename f).rename g = e.rename (g ∘ f) :=
  Proofs.rename_comp_proof f g e

-- ============================================================
-- § 2. Close-inject round trip
-- ============================================================

/-- Injecting a closed expression then closing is the identity. -/
theorem close_inject {P : Type} (e : ClosedExpr) (env : Env P) :
    (Expr.inject e).close env = e :=
  Proofs.close_inject_proof e env

-- ============================================================
-- § 3. The statement/evaluator law (expression level)
-- ============================================================

/-- **The core substitution-evaluation commutation law.**

  `eval(close env e, row) = evalParameterized env row e`

  Evaluating the closed expression `close env e` against a row
  equals evaluating the parameterized expression `e` with `env` and
  the same row. `close` replaces parameters with typed `SqlValue`
  literals, not with arbitrary expressions. -/
theorem eval_close_eq_evalParameterized {P : Type} (env : Env P) (row : RowEnv)
    (e : Expr P) :
    (e.close env).eval row = e.evalParameterized env row :=
  Proofs.eval_close_eq_evalParameterized_proof env row e

-- ============================================================
-- § 4. The statement/evaluator law (statement level)
-- ============================================================

/-- **The statement-level substitution-evaluation law.**

  `eval(close env stmt, db) = evalParameterized stmt env db`

  Closing the parameterized statement with bindings and then evaluating
  against a database snapshot is the same as evaluating the parameterized
  statement with the bindings and the same snapshot. -/
theorem eval_close_selectWhere {P : Type} (env : Env P) (db : DbSnapshot)
    (stmt : SelectWhere P) :
    (stmt.close env).eval db = stmt.evalParameterized env db :=
  Proofs.eval_close_selectWhere_proof env db stmt

-- ============================================================
-- § 5. Identity and empty substitution
-- ============================================================

/-- Substituting the empty partial environment is the identity. -/
theorem substPartial_empty {P : Type} [DecidableEq P] (e : Expr P) :
    e.substPartial (fun _ => none) = e :=
  Proofs.substPartial_empty_proof e

-- ============================================================
-- § 6. Composition: close after rename
-- ============================================================

/-- Closing a renamed expression equals closing with the composed environment. -/
theorem close_rename {P Q : Type} (f : P → Q) (env : Env Q) (e : Expr P) :
    (e.rename f).close env = e.close (env ∘ f) :=
  Proofs.close_rename_proof f env e

-- ============================================================
-- § 7. Evaluation under induced environment (rename + eval)
-- ============================================================

/-- Evaluating a renamed expression under a compatible environment
   agrees with evaluating the original under the composed environment.
   This is a Lit-map identity: `rename` only relabels parameters, it does
   not introduce column-dependent or compound subexpressions. -/
theorem evalParameterized_rename {P Q : Type} (f : P → Q) (envQ : Env Q) (envP : Env P)
    (compatible : envQ ∘ f = envP) (row : RowEnv) (e : Expr P) :
    (e.rename f).evalParameterized envQ row = e.evalParameterized envP row :=
  Proofs.evalParameterized_rename_proof f envQ envP compatible row e

-- ============================================================
-- § 8. Closed expression evaluation is parameter-independent
-- ============================================================

/-- A closed expression evaluates identically regardless of the (vacuous)
   parameter environment supplied. -/
theorem closed_eval_independent (e : ClosedExpr) (env₁ env₂ : Env Empty) (row : RowEnv) :
    e.evalParameterized env₁ row = e.evalParameterized env₂ row :=
  Proofs.closed_eval_independent_proof e env₁ env₂ row

end Silmaril.SQLite.Relational.Substitution
