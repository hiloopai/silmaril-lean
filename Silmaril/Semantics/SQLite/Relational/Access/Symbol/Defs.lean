module

public import Silmaril.Semantics.SQLite.Relational.Catalog.Defs

/-!
# Symbol footprints: resolved function, operator and collation dependencies

The set of resolved symbols (scalar functions, aggregate functions, window
functions, operators, collations) that a SQL statement **directly** uses.
Direct use means a symbol that appears in the statement's own resolved AST,
not the transitive effect of evaluating a UDF, expanding a view, or firing
a trigger—those are separate concerns of the semantic evaluator.

## Symbol identity

A `SymbolId` bundles a name with its `SymbolKind` (scalar, aggregate,
window, operator, collation) and, where available, an arity or overload
tag.  Operators are recorded by their resolved name (e.g. `+` for
`sqlite3_create_function("+", …)`).

## Explicit vs. implicit resolution

`Resolution` distinguishes:
* `explicit`: the symbol name appears literally in the SQL text.
* `implicit reason`: resolved by the engine—e.g., the default `BINARY`
  collation, the implicit `=` operator in a natural join, the implicit
  `typeof()` in `TYPEOF(x)`.  `reason` names the resolution rule.
* `default`: a registered or built-in default applied when no symbol
  is spelled out.

The footprint records resolved dependencies when available and does not
silently claim they are absent when only raw syntax is present.

## Traversal

The extraction adapter (not in this module) walks:
* `SELECT` projections and `WHERE`/`HAVING` predicates
* `GROUP BY`, `ORDER BY`, window `OVER` clauses
* Aggregate and window function calls with nested arguments
* `INSERT`/`UPDATE` value expressions and `DEFAULT` values
* `CHECK` constraints and generated-column expressions (DDL context)
* Nested sub-expressions (function arguments, `CASE`, `CAST`, etc.)

## Transport

A `SignatureMap` renames symbol identities (e.g., renaming a UDF).
`SymbolFootprint.transport` sends a footprint along an injective map.

## Coordination

This module imports only `Silmaril.Semantics.SQLite.Relational.Catalog.Defs`
(for `FunctionKind`, `FunctionArity`).  It does **not** import the physical
`AccessMap` from the sibling `Access/Defs.lean` (PR #9795) so the two can
land independently.  A combined `StatementFootprint` bundling both is
planned once both merge.  Coordinates with canonical scoped AST (d3260f81)
and SQL signatures/institutions (a31e7283).
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Symbol

open Silmaril.SQLite.Relational (FunctionKind FunctionArity)

-- ============================================================
-- § 1. Symbol kinds and identity
-- ============================================================

/-- The kind of a resolved symbol in a SQL statement. -/
inductive SymbolKind where
  /-- A scalar function: `abs(x)`, `upper(s)`, UDFs, built-ins. -/
  | scalar
  /-- An aggregate function: `sum(x)`, `count(*)`, `group_concat(x, sep)`. -/
  | aggregate
  /-- A window function: `row_number()`, `rank()`, or any aggregate used
      with an `OVER` clause. -/
  | window
  /-- An operator: `+`, `||`, `=`, `IS`, `LIKE`, `GLOB`, `BETWEEN`, etc.
      Recorded by resolved function name when the operator is implemented
      as a function registration. -/
  | operator
  /-- A collation sequence: `BINARY`, `NOCASE`, `RTRIM`, or a registered
      custom collation.  Used in `ORDER BY`, `GROUP BY`, comparisons,
      index declarations, and `CREATE TABLE` column definitions. -/
  | collation
  deriving DecidableEq, Repr

/-- Arity information for a symbol, when known.  Not every symbol in raw
    syntax has resolved arity (e.g., overloaded operators). -/
inductive Arity where
  /-- Fixed positional arity. -/
  | fixed (count : Nat)
  /-- Variadic (accepts any number of arguments). -/
  | variadic
  /-- Arity not determined from the syntax alone. -/
  | unresolved
  deriving DecidableEq, Repr

/-- Convert from the catalog's `FunctionArity` to our `Arity`. -/
def Arity.ofFunctionArity : FunctionArity → Arity
  | .fixed n => .fixed n
  | .variadic => .variadic

/-- Convert from the catalog's `FunctionKind` to our `SymbolKind`. -/
def SymbolKind.ofFunctionKind : FunctionKind → SymbolKind
  | .scalar => .scalar
  | .aggregate => .aggregate
  | .window => .window

/-- A resolved symbol identity.  The `name` is the normalized symbol name
    (e.g., `"sum"`, `"+"`, `"NOCASE"`).  The `kind` and `arity` together
    form the overload identity where available. -/
structure SymbolId where
  name : String
  kind : SymbolKind
  arity : Arity := .unresolved
  deriving DecidableEq, Repr

-- ============================================================
-- § 2. Explicit vs. implicit resolution
-- ============================================================

/-- How a symbol was resolved in the statement. -/
inductive Resolution where
  /-- The symbol name appears literally in the SQL text. -/
  | explicit
  /-- Resolved implicitly by the engine.  `reason` names the rule.
      Examples: `"default collation"`, `"natural join equality"`,
      `"implicit typeof"`. -/
  | implicit (reason : String)
  /-- A registered or built-in default applied when no symbol is
      spelled out (e.g., `BINARY` collation when none is specified). -/
  | default
  deriving DecidableEq, Repr

/-- A single resolved symbol use: identity plus how it was resolved. -/
structure SymbolUse where
  symbol : SymbolId
  resolution : Resolution
  deriving DecidableEq, Repr

-- ============================================================
-- § 3. Symbol footprint
-- ============================================================

/-- The set of resolved symbols used by a statement or expression.
    Represented as a list preserving occurrence order, with membership
    via `DecidableEq`. -/
structure SymbolFootprint where
  uses : List SymbolUse
  deriving DecidableEq, Repr

namespace SymbolFootprint

def empty : SymbolFootprint := ⟨[]⟩

def singleton (u : SymbolUse) : SymbolFootprint := ⟨[u]⟩

/-- Record an explicit use of a symbol. -/
def ofExplicit (sym : SymbolId) : SymbolFootprint :=
  singleton ⟨sym, .explicit⟩

/-- Record an implicit use of a symbol with a reason. -/
def ofImplicit (sym : SymbolId) (reason : String) : SymbolFootprint :=
  singleton ⟨sym, .implicit reason⟩

/-- Record a default-resolved symbol use. -/
def ofDefault (sym : SymbolId) : SymbolFootprint :=
  singleton ⟨sym, .default⟩

/-- Union of two footprints (concatenation, preserving order). -/
def union (f₁ f₂ : SymbolFootprint) : SymbolFootprint :=
  ⟨f₁.uses ++ f₂.uses⟩

instance : Append SymbolFootprint := ⟨union⟩

def isEmpty (f : SymbolFootprint) : Bool := f.uses.isEmpty

/-- Membership: a symbol use is in the footprint. -/
def mem (u : SymbolUse) (f : SymbolFootprint) : Prop := u ∈ f.uses

instance : Membership SymbolUse SymbolFootprint := ⟨SymbolFootprint.mem⟩

instance (u : SymbolUse) (f : SymbolFootprint) : Decidable (u ∈ f) :=
  inferInstanceAs (Decidable (u ∈ f.uses))

-- ============================================================
-- § 3a. Queries over the footprint
-- ============================================================

/-- All symbol identities in the footprint (dropping resolution info). -/
def symbols (f : SymbolFootprint) : List SymbolId :=
  f.uses.map (·.symbol)

/-- Filter to a specific kind. -/
def ofKind (f : SymbolFootprint) (k : SymbolKind) : SymbolFootprint :=
  ⟨f.uses.filter (·.symbol.kind == k)⟩

/-- All scalar function uses. -/
def scalars (f : SymbolFootprint) : SymbolFootprint := f.ofKind .scalar

/-- All aggregate function uses. -/
def aggregates (f : SymbolFootprint) : SymbolFootprint := f.ofKind .aggregate

/-- All window function uses. -/
def windows (f : SymbolFootprint) : SymbolFootprint := f.ofKind .window

/-- All operator uses. -/
def operators (f : SymbolFootprint) : SymbolFootprint := f.ofKind .operator

/-- All collation uses. -/
def collations (f : SymbolFootprint) : SymbolFootprint := f.ofKind .collation

/-- All explicitly resolved uses. -/
def explicits (f : SymbolFootprint) : SymbolFootprint :=
  ⟨f.uses.filter (·.resolution == .explicit)⟩

/-- All implicitly resolved uses. -/
def implicits (f : SymbolFootprint) : SymbolFootprint :=
  ⟨f.uses.filter fun u => match u.resolution with | .implicit _ => true | _ => false⟩

/-- All default-resolved uses. -/
def defaults (f : SymbolFootprint) : SymbolFootprint :=
  ⟨f.uses.filter (·.resolution == .default)⟩

/-- Whether the footprint contains any symbol of the given kind. -/
def hasKind (f : SymbolFootprint) (k : SymbolKind) : Bool :=
  f.uses.any (·.symbol.kind == k)

/-- Extract unique symbol names (deduplicated). -/
def symbolNames (f : SymbolFootprint) : List String :=
  (f.uses.map (·.symbol.name)).dedup

end SymbolFootprint

-- ============================================================
-- § 4. Signature maps and transport
-- ============================================================

/-- A signature map renames symbol identities.  Used to transport
    footprints under UDF renaming, alias expansion, etc.
    Non-explicit-column concerns: this renames symbol *names*,
    not table/column physical identities (those are in AccessMap). -/
structure SignatureMap where
  /-- Map a symbol identity to its renamed identity. -/
  rename : SymbolId → SymbolId

namespace SignatureMap

/-- The identity signature map. -/
def id : SignatureMap := ⟨_root_.id⟩

/-- Composition. -/
def comp (f g : SignatureMap) : SignatureMap := ⟨f.rename ∘ g.rename⟩

/-- A signature map that renames just the name, preserving kind and arity. -/
def renameFn (f : String → String) : SignatureMap :=
  ⟨fun sym => { sym with name := f sym.name }⟩

end SignatureMap

/-- Apply a signature map to a single use, preserving resolution. -/
def SymbolUse.transport (m : SignatureMap) (u : SymbolUse) : SymbolUse :=
  { u with symbol := m.rename u.symbol }

/-- Transport a footprint along a signature map. -/
def SymbolFootprint.transport (f : SymbolFootprint) (m : SignatureMap) : SymbolFootprint :=
  ⟨f.uses.map (SymbolUse.transport m)⟩

-- ============================================================
-- § 5. Builder combinators
-- ============================================================

/-- A scalar function call with known arity. -/
def scalarCall (name : String) (argCount : Nat) : SymbolFootprint :=
  .ofExplicit ⟨name, .scalar, .fixed argCount⟩

/-- A variadic scalar function call. -/
def scalarCallVariadic (name : String) : SymbolFootprint :=
  .ofExplicit ⟨name, .scalar, .variadic⟩

/-- An aggregate function call with known arity. -/
def aggregateCall (name : String) (argCount : Nat) : SymbolFootprint :=
  .ofExplicit ⟨name, .aggregate, .fixed argCount⟩

/-- A window function call. -/
def windowCall (name : String) (argCount : Nat) : SymbolFootprint :=
  .ofExplicit ⟨name, .window, .fixed argCount⟩

/-- An explicit binary operator. -/
def binaryOp (name : String) : SymbolFootprint :=
  .ofExplicit ⟨name, .operator, .fixed 2⟩

/-- An explicit unary operator. -/
def unaryOp (name : String) : SymbolFootprint :=
  .ofExplicit ⟨name, .operator, .fixed 1⟩

/-- An explicitly named collation (e.g., `COLLATE NOCASE`). -/
def explicitCollation (name : String) : SymbolFootprint :=
  .ofExplicit ⟨name, .collation⟩

/-- An implicitly resolved collation (e.g., the default `BINARY`). -/
def implicitCollation (name : String) (reason : String := "default collation") :
    SymbolFootprint :=
  .ofImplicit ⟨name, .collation⟩ reason

/-- A default collation applied when none is specified. -/
def defaultCollation (name : String := "BINARY") : SymbolFootprint :=
  .ofDefault ⟨name, .collation⟩

-- ============================================================
-- § 6. Collecting symbols from expression structures
-- ============================================================

/-- Collect the symbol footprint from a list of sub-footprints (e.g.,
    function arguments, CASE branches, expression lists). -/
def collectArgs (args : List SymbolFootprint) : SymbolFootprint :=
  args.foldl (· ++ ·) .empty

/-- Combine a function call with the footprints of its arguments.
    The function itself plus the symbols used in each argument. -/
def functionWithArgs (fn : SymbolFootprint) (args : List SymbolFootprint) : SymbolFootprint :=
  fn ++ collectArgs args

/-- Combine an aggregate call with the footprints of its arguments
    and an optional `HAVING`/`FILTER` clause footprint. -/
def aggregateWithFilter (fn : SymbolFootprint) (args : List SymbolFootprint)
    (filterClause : SymbolFootprint := .empty) : SymbolFootprint :=
  fn ++ collectArgs args ++ filterClause

/-- Combine a window function call with arguments, the window's
    `PARTITION BY`, `ORDER BY`, and frame clause footprints. -/
def windowWithClauses (fn : SymbolFootprint) (args : List SymbolFootprint)
    (partitionBy orderBy frameClause : SymbolFootprint := .empty) : SymbolFootprint :=
  fn ++ collectArgs args ++ partitionBy ++ orderBy ++ frameClause

/-- Combine footprints from SELECT projections, WHERE, GROUP BY,
    HAVING, ORDER BY, and window clauses. -/
def selectFootprint (projections whereClause groupBy having orderBy : SymbolFootprint := .empty) :
    SymbolFootprint :=
  projections ++ whereClause ++ groupBy ++ having ++ orderBy

end Silmaril.SQLite.Relational.Symbol
