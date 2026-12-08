module

/-! # SQL AST coverage map

Explicit inventory of what the scoped SQL AST models, what it defers, and what
is out of scope. This module contains no executable code.

## Modeled (this increment)

### Expressions (`Expr`)
- Column references (scope-parameterized: bare, table-qualified, db-qualified)
- Literals: NULL, integer, real, text, blob, boolean, CURRENT_TIME/DATE/TIMESTAMP
- Unary operators: negation, positive, bitwise NOT
- Binary operators: arithmetic (+, -, *, /, %), comparison (=, !=, <, <=, >, >=),
  string concatenation (||), bitwise (AND, OR, <<, >>), logical (AND, OR),
  pattern matching (LIKE, GLOB), IS / IS NOT
- NOT
- IS NULL / IS NOT NULL
- BETWEEN / NOT BETWEEN
- IN (list) / NOT IN (list)
- IN (subquery) / NOT IN (subquery)
- EXISTS / NOT EXISTS
- CASE / WHEN / THEN / ELSE / END
- CAST(expr AS type)
- Scalar function calls (`Fn`-parameterized)
- Aggregate function calls (`Agg`-parameterized, with DISTINCT/ALL mode)
- COLLATE (`Collation`-parameterized)
- Scalar subqueries
- Bound parameters (`Param`-parameterized: `Nat` for `?N`, `Empty` for closed)

### Queries (`Select`)
- SELECT with DISTINCT/ALL
- Result columns: expr AS alias, *, table.*
- FROM: table reference, subquery, JOIN (INNER, LEFT, RIGHT, FULL, CROSS)
  with ON condition
- WHERE
- GROUP BY / HAVING
- ORDER BY with ASC/DESC and NULLS FIRST/LAST
- LIMIT / OFFSET
- Compound queries: UNION, UNION ALL, INTERSECT, EXCEPT

### Statements (`Statement`)
- SELECT (embedded from query language)
- INSERT [OR conflict] INTO ... VALUES / SELECT / DEFAULT VALUES
- UPDATE [OR conflict] ... SET ... WHERE
- DELETE FROM ... WHERE
- BEGIN / COMMIT / ROLLBACK
- CREATE TABLE [IF NOT EXISTS] with column defs and table constraints
- DROP TABLE [IF EXISTS]
- ATTACH DATABASE ... AS ...
- DETACH DATABASE ...
- Extension point for additional statement forms

### Names and scopes
- Three scope levels: table, database, multi-database
- Independently parametric: `db`, `tbl`, `col` type parameters
- String specializations for all types
- Structural qualification constraints (no overqualification)
- Widening (embedding) between all scope levels
- Checked narrowing (projection) between all scope levels
- Narrowing with database resolution (`projectToDb?`)
- Functor laws (identity, composition, commutativity) for all name maps
- Injectivity conditions for maps
- Widening→narrowing round-trip theorems
- Widening composition (table→db→multi = table→multi)

### Symbol parameters (functions, aggregates, collations)
- Three independently parametric symbol dimensions: `Fn`, `Agg`, `Collation`
- Each constructor indexes into the specific dimension it uses:
  - `Expr.call` → `Fn` (scalar functions)
  - `Expr.agg` → `Agg` (aggregate functions)
  - `Expr.collate` → `Collation` (collation sequences)
- Generic `Callable` sum type separating built-in from user-defined symbols
- Built-in enumerations: `BuiltinScalarFn`, `BuiltinAggregateFn`, `BuiltinCollation`
- Concrete SQLite types: `SQLiteScalarFn`, `SQLiteAggregateFn`, `SQLiteCollation`
- String specialization: all three dimensions set to `String` for unresolved names
- Functor laws for `Callable` (identity, composition, commutativity)
- Accessor/predicate functions: `toBuiltin?`, `toUser?`, `isBuiltin`
- Transport syntax: `Callable.map`, `mapBuiltin`, `mapUser` for renaming

### Bound parameter dimension (`Param`)
- Independent type parameter on `Expr.param`: `| param (p : Param)`
- `Param = Nat`: SQLite's positional `?N` slots (the `*Str` abbreviations)
- `Param = Empty`: parameter-free (closed) expressions — the `param` constructor
  is structurally unreachable. `Closed*Str` abbreviations provided.
- Follows the `Empty`-specialization pattern established by
  `Substitution.ClosedExpr` (c33eb46a) and `Select.Select0` (96a2a474)
- **Seam with substitution (c33eb46a):**
  `Silmaril.SQLite.Relational.Substitution` owns evaluation, `close`, `inject`,
  `rename`, `substPartial` and their laws (`eval_close_eq_evalParameterized`,
  `Expr.rename_id`, `Expr.rename_comp`, `close_inject`, `close_rename`).
  This module owns only the syntactic leaf — the `Param` position in the AST.
  The substitution module's `Expr P` is a small fragment; a bridge from our
  full `Expr ... Param` to their fragment's `Substitution.Expr P` is a
  follow-up coordinated with both tasks.
- **Seam with select-where fragment (96a2a474):**
  `Silmaril.Relational.Select` uses `Col = Empty` to close column references
  in `Select0`. Our `Param = Empty` follows the same pattern, independently
  of their column-reference dimension. Neither module duplicates the other's
  slot allocation or semantic substitution.
- Orthogonal to scope level and symbol identity: the same `Param` applies at
  table, database and multi-database scope, and varying `Param` does not
  affect `Fn`, `Agg`, `Collation`, `Ref` or `TableRef`.

### Symbol-resolution restrictions

The AST is intentionally *pre-resolution*: function and collation names are
syntactic tokens, not resolved references. Resolution is a semantic pass:

1. **Scalar functions** (`Fn`): resolved against `CatalogObjects.functions`
   where `kind = .scalar`. Arity is checked against `FunctionArity`.
   Built-in functions (e.g. `abs`, `length`) are always available; user-defined
   functions require explicit registration.

2. **Aggregate functions** (`Agg`): resolved against `CatalogObjects.functions`
   where `kind = .aggregate`. The `Distinctness` modifier is validated per-function
   (e.g. `COUNT(DISTINCT x)` is valid, `MAX(DISTINCT x)` is semantically equivalent
   to `MAX(x)`). `COUNT(*)` is represented as an aggregate with empty arguments.

3. **Collation sequences** (`Collation`): resolved against
   `CatalogObjects.collations`. Every column has a default collation (BINARY unless
   overridden by the schema); `COLLATE` in an expression overrides it for that
   comparison. Collation names are case-insensitive in SQLite.

4. **Scope independence**: symbol and parameter resolution is orthogonal to scope level.
   The same function/aggregate/collation name resolves identically at table,
   database and multi-database scope. The scope parameters (`Ref`, `TableRef`)
   govern name qualification; the symbol parameters (`Fn`, `Agg`, `Collation`)
   govern callable/collation identity; the parameter dimension (`Param`) governs
   how bound variables appear on expression leaves.

5. **Transport**: when the catalog is extended (new functions registered),
   an AST at the old catalog can be transported to the new catalog by mapping
   the symbol parameters. The institutions/signatures task will formalize
   the transport functors and satisfaction conditions.

## Planned (follow-up increments)

### AST-level traversals
- `Expr.map`, `Select.map`, `Statement.map`: structural rename traversals
  applying name-level maps to every position in the AST
- Symbol-level maps: `Expr.mapFn`, `Expr.mapAgg`, `Expr.mapCollation`
  for independently renaming each symbol dimension
- Parameter-level map: `Expr.mapParam` for renaming bound parameters
- Functor laws for AST maps (composition, identity)
- AST-level widening/narrowing using map traversals

### Parameter bridge (coordinated with c33eb46a and 96a2a474)
- Bridge from `Expr Ref TableRef Fn Agg Collation Param` to
  `Substitution.Expr P` for the semantic substitution/evaluation fragment
- `Expr.close` / `Expr.inject` on the full AST (not just the small fragment)
- Formal proof that `Param = Empty` expressions are closed: no `param`
  leaves survive in the syntax tree
- Parameterized `Prepared` model generalized beyond one-slot `Int64` binding

### Additional expression forms
- Window functions: `OVER (PARTITION BY ... ORDER BY ...)`
- Common table expressions (WITH / WITH RECURSIVE)
- RAISE(...)
- Aggregate filters: `agg(...) FILTER (WHERE ...)`
- Row value constructors

### Additional query forms
- VALUES clause as top-level query
- NATURAL JOIN, USING clause
- INDEXED BY / NOT INDEXED hints

### Additional statement forms (via extension or direct)
- CREATE INDEX / DROP INDEX
- CREATE VIEW / DROP VIEW
- CREATE TRIGGER / DROP TRIGGER
- ALTER TABLE (ADD COLUMN, RENAME, DROP COLUMN)
- REINDEX, ANALYZE, VACUUM
- PRAGMA
- SAVEPOINT / RELEASE SAVEPOINT
- EXPLAIN / EXPLAIN QUERY PLAN
- UPSERT (INSERT ... ON CONFLICT)

### Integration
- Bridge to existing `Silmaril.SQLite.Relational.Compiler.ParserSig` (AST parameter)
- Bridge to `Silmaril.SQLite.Relational.Compiler.CompilerSig` (catalog interaction)
- Bridge to `Silmaril.SQLite.Relational.Substitution` for semantic
  substitution/evaluation (parameter dimension coordination)
- Bridge to `Silmaril.Relational.Select` for FROM-scoped column references
- Connection to relational `QueryRel` for soundness proofs
- Connection to `Machine.SQLite.Parser.Statement` for the point-read profile
- Institution/signature formalization for symbol resolution

## Out of scope (not modeled)
- Full SQLite grammar (this is a typed, scoped *subset*)
- SQL dialects other than SQLite (MySQL, PostgreSQL, etc.)
- Syntactic sugar normalization (e.g., `!=` vs `<>`)
- Whitespace, comments, or formatting
- Name resolution / scope checking (semantic, not syntactic)
- Type checking / type inference (semantic)
- Query optimization / rewriting
-/
