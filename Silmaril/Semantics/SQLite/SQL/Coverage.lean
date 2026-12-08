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
- Function calls (with DISTINCT modifier)
- COLLATE
- Scalar subqueries
- Bound parameters (?N)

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

## Planned (follow-up increments)

### AST-level traversals
- `Expr.map`, `Select.map`, `Statement.map`: structural rename traversals
  applying name-level maps to every position in the AST
- Functor laws for AST maps (composition, identity)
- AST-level widening/narrowing using map traversals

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
- Connection to relational `QueryRel` for soundness proofs
- Connection to `Machine.SQLite.Parser.Statement` for the point-read profile

## Out of scope (not modeled)
- Full SQLite grammar (this is a typed, scoped *subset*)
- SQL dialects other than SQLite (MySQL, PostgreSQL, etc.)
- Syntactic sugar normalization (e.g., `!=` vs `<>`)
- Whitespace, comments, or formatting
- Name resolution / scope checking (semantic, not syntactic)
- Type checking / type inference (semantic)
- Query optimization / rewriting
-/
