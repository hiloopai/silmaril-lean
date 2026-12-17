module

/-! # SQL symbol types: functions, aggregates and collation sequences

Parametric symbol types for SQL AST nodes that reference callable functions
and collation sequences. Each symbol dimension is independently parametric:
the AST is generic in `Fn` (scalar functions), `Agg` (aggregate functions)
and `Collation` (collation sequences).

**Built-in vs user-defined.** The `Callable` sum type separates a fixed set
of built-in symbols from user-defined extensions. Built-in enumerations for
SQLite's core functions and collation sequences are provided. The `String`
specialization uses `String` for all symbol positions, matching the unresolved
syntactic representation.

**Arity.** Function arity is not encoded in the AST's type parameters—the AST
records the argument list structurally (`List Expr`). Arity constraints belong
to the catalog/signature layer, which validates that a function call's argument
count matches its declaration. See `Silmaril.SQLite.Relational.Catalog.FunctionArity`.

**Symbol resolution.** Resolution of function and collation names to catalog
declarations is a semantic operation, not a syntactic one. The AST records the
*syntactic* name; the compiler/interpreter resolves it against the catalog's
`CatalogObjects.functions` and `CatalogObjects.collations`. A separate
institutions/signatures task will formalize the resolution interface; this
module owns the canonical syntactic representation. -/

@[expose] public section

namespace Silmaril.SQLite.SQL

-- ============================================================
-- § 1. Generic callable sum type
-- ============================================================

/-- A reference to a callable symbol: either a fixed built-in or a user-defined
extension. The `Builtin` parameter is typically an enumeration of known built-in
symbols; `User` is the type of user-defined symbol names (often `String`).

This type provides the built-in/user-defined separation for each symbol
dimension independently. The AST's `Fn`, `Agg` and `Collation` parameters
can each be instantiated with `Callable BuiltinX String` to get a typed
separation, or with plain `String` for unresolved syntactic names. -/
inductive Callable (Builtin User : Type) where
  /-- A built-in symbol from the fixed set. -/
  | builtin (f : Builtin)
  /-- A user-defined symbol. -/
  | user (name : User)
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

namespace Callable

variable {B B₁ B₂ U U₁ U₂ : Type}

/-- Map the built-in component. -/
def mapBuiltin (f : B₁ → B₂) : Callable B₁ U → Callable B₂ U
  | .builtin b => .builtin (f b)
  | .user u => .user u

/-- Map the user-defined component. -/
def mapUser (f : U₁ → U₂) : Callable B U₁ → Callable B U₂
  | .builtin b => .builtin b
  | .user u => .user (f u)

/-- Map both components simultaneously. -/
def map (fb : B₁ → B₂) (fu : U₁ → U₂) : Callable B₁ U₁ → Callable B₂ U₂
  | .builtin b => .builtin (fb b)
  | .user u => .user (fu u)

/-- Extract the built-in variant, if present. -/
def toBuiltin? : Callable B U → Option B
  | .builtin b => some b
  | .user _ => none

/-- Extract the user-defined variant, if present. -/
def toUser? : Callable B U → Option U
  | .builtin _ => none
  | .user u => some u

/-- Is this a built-in symbol? -/
def isBuiltin : Callable B U → Bool
  | .builtin _ => true
  | .user _ => false

end Callable

-- ============================================================
-- § 2. SQLite built-in scalar functions
-- ============================================================

/-- A representative subset of SQLite's built-in scalar functions.
This is not exhaustive; the full set depends on compile-time options
and loaded extensions. Functions not listed here are represented via the
user-defined (`Callable.user`) variant when using `SQLiteScalarFn`.

See <https://www.sqlite.org/lang_corefunc.html>. -/
inductive BuiltinScalarFn where
  | abs | char_ | coalesce | glob | hex | ifnull
  | iif | instr | last_insert_rowid | length | like
  | likelihood | likely | lower | ltrim | max | min
  | nullif | printf | quote | randomblob | replace_
  | round | rtrim | substr | trim | typeof
  | unicode | unlikely | upper | zeroblob
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 3. SQLite built-in aggregate functions
-- ============================================================

/-- SQLite's built-in aggregate functions. `countAll` represents the special
`COUNT(*)` form (no arguments, counts all rows); `count` represents
`COUNT(expr)` (counts non-NULL values of its argument).

See <https://www.sqlite.org/lang_aggfunc.html>. -/
inductive BuiltinAggregateFn where
  | avg | count | countAll | groupConcat | max | min | sum | total
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 4. SQLite built-in collation sequences
-- ============================================================

/-- SQLite's three built-in collation sequences. Additional collations are
registered at runtime via `sqlite3_create_collation` and represented by
`Callable.user` when using `SQLiteCollation`.

See <https://www.sqlite.org/datatype3.html#collation>. -/
inductive BuiltinCollation where
  /-- Compares bytes directly (memcmp). The default for all columns. -/
  | binary
  /-- Folds ASCII upper-case to lower-case before comparing. -/
  | nocase
  /-- Like BINARY but trailing spaces are ignored. -/
  | rtrim
  deriving DecidableEq, Repr, BEq, Hashable, Inhabited

-- ============================================================
-- § 5. SQLite concrete callable types
-- ============================================================

/-- Scalar function reference with built-in/user-defined separation. -/
abbrev SQLiteScalarFn := Callable BuiltinScalarFn String

/-- Aggregate function reference with built-in/user-defined separation. -/
abbrev SQLiteAggregateFn := Callable BuiltinAggregateFn String

/-- Collation reference with built-in/user-defined separation. -/
abbrev SQLiteCollation := Callable BuiltinCollation String

-- ============================================================
-- § 6. Symbol-resolution restrictions (documentation)
-- ============================================================

/-!
### Symbol-resolution restrictions

The AST is intentionally *pre-resolution*: function and collation names are
syntactic tokens, not resolved references. Resolution is a semantic pass that
depends on the connection's catalog state:

1. **Scalar functions** (`Fn`): resolved against `CatalogObjects.functions`
   where `kind = .scalar`. Arity is checked against `FunctionArity`.
2. **Aggregate functions** (`Agg`): resolved against `CatalogObjects.functions`
   where `kind = .aggregate` (or `.window` for window-eligible aggregates).
   The `Distinctness` modifier is validated per-function.
3. **Collation sequences** (`Collation`): resolved against
   `CatalogObjects.collations`. Every column has a default collation
   (BINARY unless overridden by the schema); `COLLATE` in an expression
   overrides it for that comparison.

The institutions/signatures task will formalize:
- The signature functor mapping syntactic names to catalog entries
- Transport of resolved ASTs across catalog extensions (adding functions)
- Satisfaction conditions (every referenced symbol has a declaration)
-/

end Silmaril.SQLite.SQL
