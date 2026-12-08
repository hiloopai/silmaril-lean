# SQL operator institution

`Silmaril.Logic.SqlOperator.Thms` exports the SQL operator institution: a
functor `SqlOpSig BaseSorts ⥤ Room` over sort-indexed operator signatures,
with the satisfaction condition proved.
[Public API](../../Silmaril/Logic/SqlOperator/Thms.lean) · [Definitions](../../Silmaril/Logic/SqlOperator/Defs.lean) · [Examples](../../Silmaril/Logic/SqlOperator/Checks.lean)

## Signatures

An `SqlOpSig BaseSorts` bundles three typed symbol families:

| Family       | Indexing                      | Evaluation protocol   |
|-------------|-------------------------------|-----------------------|
| `Scalar`     | `(n : ℕ) → (Fin n → BS) → BS → Type` | Row-local, may fail   |
| `Collation`  | `BS → Type`                   | Binary comparison, total |
| `Aggregate`  | `BS → BS → Type`              | Fold over column, may fail |

Each scalar has a many-sorted arity `Fin n → BaseSorts` and a result sort,
following the EQ convention (Goguen–Burstall, App. A1, Definition 48).  Collations
fix the sort they compare.  Aggregates name an input and output sort.

A signature morphism `σ : S ⟶ T` maps each symbol to one of the same type in the
target, preserving all sort indices.  The resulting category is
`Category (SqlOpSig BaseSorts)`.

## Expressions and evaluation

`Expr S Ctx s` is a resolved expression of sort `s` over signature `S` and context
`Ctx : Fin k → BaseSorts`.  Constructors:
  * `var i` — a context variable.
  * `app f args` — a scalar application (`args : ∀ j, Expr S Ctx (w j)`).

Collation comparisons produce orderings (not sort-typed values) and appear
as sentence atoms (`Atomic.cmpOrd`), not expression constructors.

`Expr.eval M ρ` evaluates an expression in an `Interp S` under an `Env M Ctx`.
Evaluation may fail (`Option`), modelling SQL NULL propagation, cast errors,
division by zero, etc.  Each sub-expression result is passed as an `Option`
to `evalScalar`, which decides how to handle failures (most SQL scalars
propagate `none`).

`Expr.translate σ` maps an expression along a morphism.  The key lemma is

    Expr.eval_translate : (e.translate σ).eval M ρ = e.eval (M.reduct σ) ρ

where `Interp.reduct σ M` is the standard contravariant reduct.

## Sentences and satisfaction

A `Sentence S` packages a context width `k`, sorts `Fin k → BaseSorts`,
and a `Body S Ctx`.  Bodies are Boolean closures of atomic observations:
  * `Atomic.eq lhs rhs` — definite equality: both evaluate to the same value.
  * `Atomic.cmpOrd c lhs rhs ord` — collation comparison yields `ord`.

`Atomic.holds M ρ` is the satisfaction relation.  For equations, both sides must
evaluate to `some v`; for comparisons, both must evaluate and the collation must
yield the specified ordering.

**Partial definedness, not three-valued logic.**  Failed evaluation (cast error,
division by zero, type mismatch) falsifies the atom: `none` means the expression
does not produce a value.  This is a *partial definedness* model.  SQL NULL is a
carrier value with its own propagation rules (`NOT NULL = NULL`, `NULL AND FALSE
= FALSE`); modelling those requires an explicit three-valued carrier and an
`UNKNOWN` truth value at the sentence level (follow-up).

`Sentence.valid M φ` universally quantifies over all environments.  The
institution's satisfaction condition is

    Sentence.valid_translate : (φ.translate σ).valid M ↔ φ.valid (M.reduct σ)

which is proved by the chain `eval_translate → holds_translate → valid_translate`.

## Room functor and institution

The room at each signature `S` has:
  * Sentences: `Sentence S`.
  * Models: `Interp S` with a discrete `Category.{0}` instance (no non-trivial
    model morphisms in this fragment), following the EQ pattern.
  * Satisfaction: `Sentence.valid`.

The corridor of a morphism translates sentences forwards and reduces models
backwards, with the satisfaction condition as above.  The institution is

    institution BaseSorts : SqlOpSig BaseSorts ⥤ Room

packaged as `inst BaseSorts : Inst`.

## Relationship to existing work

**This repository.**
  * `Silmaril.Logic.RelationalQuery` handles the table/database level (which
    columns are visible).  The operator signature handles the function/collation
    vocabulary.  The two compose: a full SQL institution pairs a query schema
    with an operator signature, with query morphisms acting on column references
    and operator morphisms acting on function calls.
  * `Silmaril.Semantics.SQLite.Relational.Catalog.CatalogObjects` has
    `CollationDecl`, `FunctionDecl`, `FunctionKind`, `FunctionArity` — these
    are the concrete metadata that a SQLite-specific `SqlOpSig Affinity` would
    be built from.
  * `Silmaril.Machine.SQLite.DateTime.Institution` is an existing
    specialisation for datetime functions; it uses the fragments infrastructure
    with a subset-ordered signature.

**Literature.**
  * Goguen & Burstall, "Institutions" (JACM 39(1), 1992): EQ has a single
    universe of operation symbols.  SQL needs three families because scalars,
    collations and aggregates have different evaluation protocols.
  * Goguen & Roşu, "Institution morphisms" (Formal Aspects 13, 2002, §6):
    works at the full-query level (signatures = database schemas, sentences =
    SQL queries).  Our operator-level signatures are finer-grained.
  * Mossakowski, Diaconescu & Tarlecki, "What is a logic translation?" (Logica
    Universalis 3, 2009): provides the general institution framework we build on.
  * Spivak, "Functorial data migration" (Inf. Comput. 217, 2012): models schema
    mappings as functors between categories of tables.  Orthogonal to operator
    vocabulary.

## Overloaded and fallible symbols

Overload resolution produces distinct resolved symbols.  Fallibility is modelled
by `Option` in the interpretation: `evalScalar` receives each sub-expression
result as an `Option` (each may have failed) and returns `Option` for its own
result.  Most SQL scalars propagate `none` (NULL); the interpretation is free to
use monadic `do`/`←` for this.  `none` means the expression does not evaluate
(partial definedness), not that it evaluates to SQL NULL.  A morphism maps to a
symbol of the same sort profile, so error propagation is preserved.

## Why arbitrary renames, scope elimination and grouping/collation changes are not automatic

| Operation                | Why it fails                                       |
|--------------------------|----------------------------------------------------|
| Arbitrary rename         | Morphisms preserve the sort contract.  Renaming `abs : Int → Int` to `length : Text → Int` violates the arity. |
| Scope elimination        | Dropping a symbol is a signature *inclusion* in the reverse direction, not a forward morphism. |
| Grouping/collation change | Changing the collation changes which rows are grouped, hence which aggregate results appear.  The collation is baked into the signature; changing it requires a new interpretation, not a reduct. |

## Follow-up boundaries

* Wire to `RelationalQuery.institution` (compose operator + schema signatures).
* Wire to the SQLite-specific `CatalogObjects` for a concrete `SqlOpSig`.
* Wire to the AST PR (d3260f81) when its API is ready.
* SQL NULL as a carrier value with three-valued propagation (`NOT NULL = NULL`,
  `NULL AND FALSE = FALSE`), requiring an explicit `UNKNOWN` truth value.
* Subtyping / coercion-based sort morphisms (order-sorted SQL).
* Window functions (require OVER clauses in the aggregate model).
* Non-trivial model morphisms (algebra homomorphisms that commute with evaluation).

## Verification

```sh
set -- +Silmaril.Logic.SqlOperator.Checks
lake build --wfail "$@"
```
