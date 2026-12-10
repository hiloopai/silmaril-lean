module

public import Silmaril.Semantics.SQLite.Relational.Catalog.Defs

/-! # Relational index specification and satisfaction

SQLite 3.51.0 file format reference, §2.6.1–§2.6.3.

An index is a B-tree whose entries project a table's rows into a key
domain, optionally filtered by a partial predicate, and optionally
constrained by a UNIQUE requirement.  This module specifies the
relational (non-physical) layer: what an index's declared schema
means about its expected contents, independent of B-tree structure
or page layout.

## Scope

Modeled:
- Ordinary and UNIQUE indexes
- Column-reference and expression index terms
- Full and partial indexes (WHERE predicate evaluating to SQL TRUE;
  FALSE and NULL excluded)
- Per-column collation declarations
- ASC/DESC column order
- Schema format behavior (format ≥ 4 for expression indexes and DESC)
- Key vs. locator/payload structure: (projected logical key, locator)
- Rowid tables and WITHOUT ROWID tables (composite PK suffix,
  suppression rules, collation preservation)
- Explicit indexes (CREATE INDEX) and constraint-generated indexes
  (PRIMARY KEY, UNIQUE constraints → automatic/internal indexes)
- Deterministic expression admissibility
- Affinity/expression coercion via parameterized evaluation
- NULL uniqueness: NULLs are distinct for UNIQUE; PRIMARY KEY columns
  require NOT NULL separately (do not conflate)

Not modeled (explicitly excluded):
- Transient indexes (optimizer-created for ORDER BY / GROUP BY)
- Virtual table indexes (xBestIndex / xFilter)
- Physical B-tree layout, page structure, sort order bytes
- Concurrent modification / MVCC

## Representation

An index entry is either:
- **Full physical key** (for WITHOUT ROWID tables): the index columns
  followed by the remaining PK columns not already present
- **Projected logical key + locator** (for rowid tables): the index
  columns followed by the rowid

Both representations are modeled.  The `IndexEntry` type carries the
projected key and the locator.

## SQLite reference

Index record format (§2.6.1): each entry in an index B-tree stores
a record with one field for each indexed column plus the rowid (or
the remaining PK columns for WITHOUT ROWID).

UNIQUE semantics: NULL values are considered distinct.  Two index
entries conflict only when their key portions are equal AND every key
field is non-NULL.

Partial indexes (§2.6.2): a WHERE clause restricts which rows produce
index entries.  Only rows where the predicate evaluates to SQL TRUE
(not NULL, not FALSE) are indexed.

## Assumptions

- Collation comparisons are provided by a `CollationEnv` parameter.
  We assume BINARY when no collation is specified (SQLite default).
- Expression evaluation is provided by an `ExprEval` parameter that
  must be deterministic for indexed expressions.
- Schema format ≥ 4 (SQLite 3.51.0 default) for expression indexes
  and DESC support.

## Coverage map

| Feature | Status |
|---|---|
| Column index (ordinary) | ✓ |
| Column index (UNIQUE) | ✓ |
| Expression index | ✓ |
| Partial index (WHERE) | ✓ |
| Collation per column | ✓ |
| ASC/DESC per column | ✓ (affects ordering predicate) |
| Rowid table locator | ✓ |
| WITHOUT ROWID PK suffix | ✓ |
| PK column suppression | ✓ |
| Auto-index / internal index | ✓ (IndexOrigin) |
| Explicit CREATE INDEX | ✓ (IndexOrigin) |
| Transient index | ✗ separate |
| Virtual table index | ✗ separate |
| FTS / R*Tree index | ✗ separate |
-/
@[expose] public section
namespace Silmaril.SQLite.Relational.Index

open Silmaril.SQLite.Relational

universe u

/-! ## Utilities -/

/-- Zip three lists into a list of triples, truncating to the shortest. -/
def zip3 {α β γ : Type _} : List α → List β → List γ → List (α × β × γ)
  | a :: as, b :: bs, c :: cs => (a, b, c) :: zip3 as bs cs
  | _, _, _ => []

/-! ## Collation environment

SQLite comparison semantics (§3.4, `sqlite3MemCompare`):

**Storage-class order:** NULL < integer/real < text < blob.  Values of
different storage classes compare by class, never by content.  An integer
and a real compare numerically when both are numeric.

**Collation:** a collation affects only text-vs-text comparisons.  When
both operands are text, the named collation orders them.  Integer, real,
blob and NULL comparisons are collation-independent.

**Default collation:** BINARY unless the column definition or index DDL
specifies another.  `COLLATE NOCASE` on a column is inherited by any
index that references that column, unless the index overrides it.

**Unknown collations:** a CREATE INDEX naming a collation not registered
via `sqlite3_create_collation` fails at DDL time (SQLITE_ERROR).  At
query time, an unknown collation is a hard error.  The relational model
uses `resolveStrict` to detect this; `resolve` falls back to BINARY for
convenience in examples where the collation is known to be registered. -/

/-- A collation environment provides named comparison functions.
Each collation maps two `SqlValue`s to an `Ordering`. -/
structure CollationEnv where
  /-- Look up a named collation. `none` for unregistered names. -/
  compare : String → Option (SqlValue → SqlValue → Ordering)
  /-- The built-in BINARY collation. Always available. -/
  binary : SqlValue → SqlValue → Ordering

namespace CollationEnv

/-- Resolve a collation name, falling back to BINARY for unregistered
names.  Use `resolveStrict` when unknown collations must be rejected. -/
def resolve (env : CollationEnv) (name : Option String) : SqlValue → SqlValue → Ordering :=
  match name with
  | none => env.binary
  | some n => (env.compare n).getD env.binary

/-- Strict collation resolution: returns `none` for unregistered collation
names instead of falling back to BINARY.  `none` for no collation name
(BINARY is always available). -/
def resolveStrict (env : CollationEnv) (name : Option String) :
    Option (SqlValue → SqlValue → Ordering) :=
  match name with
  | none => some env.binary
  | some n => env.compare n

/-- Two values are equal under a resolved collation. -/
def valEq (env : CollationEnv) (collation : Option String) (a b : SqlValue) : Bool :=
  env.resolve collation a b == .eq

end CollationEnv

/-! ## Expression evaluation -/

/-- An expression evaluator, parameterized by the expression type.
For indexed expressions, evaluation must be deterministic. -/
structure ExprEval (Expr : Type) where
  /-- Evaluate an expression given column values. -/
  eval : {n : Nat} → Expr → (Fin n → SqlValue) → Option SqlValue
  /-- A predicate asserting determinism. -/
  deterministic : Expr → Bool

/-! ## Schema format -/

/-- Schema format version. Format 4 (default since SQLite 3.3.0) enables
expression indexes and DESC support. -/
inductive SchemaFormat where
  | format1 | format2 | format3 | format4
  deriving DecidableEq, Repr

def SchemaFormat.supportsExprIndex : SchemaFormat → Bool
  | .format4 => true | _ => false

def SchemaFormat.supportsDesc : SchemaFormat → Bool
  | .format4 => true | _ => false

/-! ## Index origin -/

/-- How an index came to exist.  Stock SQLite distinguishes these in
`PRAGMA index_list` via the `origin` column (`c`, `pk`, or plain). -/
inductive IndexOrigin where
  | createIndex | uniqueConstraint | primaryKey
  deriving DecidableEq, Repr

/-! ## Index key structure -/

/-- A single component of an index key, before evaluation. -/
inductive IndexKeyTerm (tableWidth : Nat) (Expr : Type) where
  | column (position : Fin tableWidth)
  | expression (expr : Expr)

/-- A single column of an index specification with its metadata. -/
structure IndexKeyColumn (tableWidth : Nat) (Expr : Type) where
  term : IndexKeyTerm tableWidth Expr
  collation : Option String := none
  descending : Bool := false

/-- Collation and sort direction for a PK column declaration.
Used for WITHOUT ROWID locator comparison and physical suffix
suppression. -/
structure PKColumnInfo where
  collation : Option String := none
  descending : Bool := false
  deriving DecidableEq, Repr

/-- The locator that accompanies the projected key in an index entry. -/
inductive Locator where
  | rowid (id : Int64)
  | compositePK (values : List SqlValue)
  deriving DecidableEq

/-- An index entry: the projected key values paired with a locator.
No `deriving Repr` because `SqlValue` does not derive `Repr`. -/
structure IndexEntry where
  key : List SqlValue
  locator : Locator
  deriving DecidableEq

/-! ## Index specification -/

/-- A resolved index declaration with all information needed to
compute expected entries from a table snapshot. -/
structure IndexSpec (Affinity Expr : Type) where
  name : String
  table : String
  tableWidth : Nat
  columns : List (IndexKeyColumn tableWidth Expr)
  columnsNonempty : columns ≠ []
  unique : Bool := false
  predicate : Option Expr := none
  origin : IndexOrigin := .createIndex
  organization : TableOrganization (Fin tableWidth)
  primaryKeyColumns : List (Fin tableWidth) := []

namespace IndexSpec

variable {Affinity Expr : Type}

def keyWidth (spec : IndexSpec Affinity Expr) : Nat := spec.columns.length

/-- The column positions referenced by column-type key terms. -/
def referencedColumns (spec : IndexSpec Affinity Expr) : List (Fin spec.tableWidth) :=
  spec.columns.filterMap fun col =>
    match col.term with
    | .column pos => some pos
    | .expression _ => none

/-- Expression terms require format ≥ 4. -/
def exprAdmissible (spec : IndexSpec Affinity Expr) (fmt : SchemaFormat) : Bool :=
  spec.columns.all fun col =>
    match col.term with
    | .column _ => true
    | .expression _ => fmt.supportsExprIndex

/-- DESC columns require format ≥ 4. -/
def descAdmissible (spec : IndexSpec Affinity Expr) (fmt : SchemaFormat) : Bool :=
  spec.columns.all fun col => !col.descending || fmt.supportsDesc

/-- All expression terms must be deterministic. -/
def exprDeterministic (spec : IndexSpec Affinity Expr) (eval : ExprEval Expr) : Bool :=
  spec.columns.all fun col =>
    match col.term with
    | .column _ => true
    | .expression expr => eval.deterministic expr

/-- A partial predicate, if present, must also be deterministic. -/
def predicateDeterministic (spec : IndexSpec Affinity Expr) (eval : ExprEval Expr) : Bool :=
  spec.predicate.all eval.deterministic

/-- Full admissibility. -/
def admissible (spec : IndexSpec Affinity Expr) (fmt : SchemaFormat) (eval : ExprEval Expr) : Bool :=
  spec.exprAdmissible fmt && spec.descAdmissible fmt &&
    spec.exprDeterministic eval && spec.predicateDeterministic eval

end IndexSpec

/-! ## Lifting an `IndexDecl` from the catalog -/

/-- Resolve a catalog `IndexDecl` against a `TableSchema` to produce
an `IndexSpec`.  Returns `none` when a referenced column name is not
found in the schema. -/
def IndexSpec.ofDecl {Affinity Expr : Type}
    (name : String)
    (decl : IndexDecl Expr)
    (schema : TableSchema Affinity Expr)
    (origin : IndexOrigin := .createIndex) :
    Option (IndexSpec Affinity Expr) := do
  let resolvedCols ← decl.columns.mapM fun col => do
    let term ← match col.term with
      | .column colName => do
        let idx ← schema.findColumn colName
        pure (IndexKeyTerm.column idx)
      | .expression expr => pure (IndexKeyTerm.expression expr)
    pure { term, collation := col.collation, descending := col.descending :
      IndexKeyColumn schema.width Expr }
  if h : resolvedCols = [] then none
  else
    let pkCols := match schema.organization with
      | .withoutRowid =>
        match schema.primaryKey with
        | some pk => pk.columns
        | none => []
      | .rowid _ => []
    pure {
      name
      table := decl.table
      tableWidth := schema.width
      columns := resolvedCols
      columnsNonempty := h
      unique := decl.unique
      predicate := decl.predicate
      origin
      organization := schema.organization
      primaryKeyColumns := pkCols
    }

/-! ## Restricted-fragment adapter: `Formats.Sqlite.Integrity.IndexDef`

`Formats.Sqlite.Integrity.IndexDef` on main defines the restricted index
fragment: column-only (no expressions), ascending, BINARY collation, full
(no WHERE), rowid table, explicit origin.  Its fields are:

    structure IndexDef where
      name    : String
      table   : String
      columns : List Nat
      unique  : Bool

The Semantics region cannot import the Formats region (regions.toml), so
the adapter uses the same field shapes without an import.  The Formats-
side bridge (`Formats → Semantics`) is a trivial field rename:

    Formats.Sqlite.Integrity.IndexDef   ──ofColumnIndices──▶   IndexSpec Empty Empty
                                        ◀──toColumnIndices?──

The inventory's `Descriptor.toRestricted?` (PR #9841) already projects to
`IndexDef`; composing with `ofColumnIndices` completes the chain:

    Descriptor ─toRestricted?→ IndexDef ─ofColumnIndices→ IndexSpec
-/

/-- Lift a restricted column-only index to an `IndexSpec`.  This accepts
the same data as `Formats.Sqlite.Integrity.IndexDef`: column positions as
natural numbers with an in-bounds proof, plus the table width.

The restricted fragment is: ascending, BINARY collation, no expressions,
no partial predicate, rowid table, explicit `CREATE INDEX` origin. -/
def IndexSpec.ofColumnIndices
    (name table : String)
    (tableWidth : Nat)
    (columns : List (Fin tableWidth))
    (hne : columns ≠ [])
    (unique : Bool := false) : IndexSpec Empty Empty where
  name := name
  table := table
  tableWidth := tableWidth
  columns := columns.map fun pos => { term := .column pos }
  columnsNonempty := by simp [List.map_eq_nil_iff]; exact hne
  unique := unique
  predicate := none
  origin := .createIndex
  organization := .rowid none
  primaryKeyColumns := []

/-- Project an `IndexSpec` back to the restricted fragment, returning
the column indices as `List Nat`.  Returns `none` when the spec uses
features outside the restricted domain (expressions, collation, DESC,
partial predicate, WITHOUT ROWID, non-explicit origin). -/
def IndexSpec.toColumnIndices? {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr) :
    Option (String × String × List Nat × Bool) := do
  -- Reject non-explicit origin
  guard (spec.origin == .createIndex)
  -- Reject partial indexes
  guard spec.predicate.isNone
  -- Reject WITHOUT ROWID
  match spec.organization with
  | .rowid _ => pure ()
  | .withoutRowid => none
  -- Extract column positions, rejecting expressions, collation and DESC
  let cols ← spec.columns.mapM fun col => do
    guard (col.collation.isNone)
    guard (!col.descending)
    match col.term with
    | .column pos => pure pos.val
    | .expression _ => none
  pure (spec.name, spec.table, cols, spec.unique)

/-- Map between `IndexOrigin` and the inventory's `Origin` three-way tag.
The correspondence is:
- `IndexOrigin.createIndex`      ↔  `Inventory.Origin.explicit`
- `IndexOrigin.primaryKey`       ↔  `Inventory.Origin.primaryKey`
- `IndexOrigin.uniqueConstraint` ↔  `Inventory.Origin.uniqueConstraint`
-/
def IndexOrigin.toInventoryTag : IndexOrigin → String
  | .createIndex => "c"
  | .primaryKey => "pk"
  | .uniqueConstraint => "u"

def IndexOrigin.ofInventoryTag? : String → Option IndexOrigin
  | "c"  => some .createIndex
  | "pk" => some .primaryKey
  | "u"  => some .uniqueConstraint
  | _    => none

/-! ## Computing expected index entries -/

/-- SQL three-valued truth for partial-index predicates. -/
inductive SqlTruth where
  | sqlTrue | sqlFalse | sqlNull
  deriving DecidableEq, Repr

def SqlTruth.isTrue : SqlTruth → Bool
  | .sqlTrue => true
  | .sqlFalse | .sqlNull => false

section EntryComputation

variable {Affinity Expr : Type}
  (spec : IndexSpec Affinity Expr)
  (eval : ExprEval Expr)

/-- Evaluate one key column for a given row. -/
def evalKeyTerm (row : Fin spec.tableWidth → SqlValue)
    (col : IndexKeyColumn spec.tableWidth Expr) : Option SqlValue :=
  match col.term with
  | .column pos => some (row pos)
  | .expression expr => eval.eval expr row

/-- Compute the projected key for a row. -/
def projectedKey (row : Fin spec.tableWidth → SqlValue) : Option (List SqlValue) :=
  spec.columns.mapM (evalKeyTerm spec eval row)

/-- Evaluate the partial-index predicate for a row.
Full indexes always return `sqlTrue`. -/
def evalPredicate (row : Fin spec.tableWidth → SqlValue) : Option SqlTruth :=
  match spec.predicate with
  | none => some .sqlTrue
  | some expr => do
    let result ← eval.eval expr row
    match result with
    | .null => pure .sqlNull
    | .integer v => pure (if v.toInt = 0 then .sqlFalse else .sqlTrue)
    | _ => pure .sqlTrue

/-- Whether a row passes the partial-index filter.
Returns `some true` for included rows, `some false` for excluded rows
(predicate evaluates to FALSE or NULL), and `none` when the predicate
evaluation itself fails (non-deterministic expression, evaluation error).

The distinction between `some false` (excluded) and `none` (failure) is
critical: `expectedEntries` drops both, but `AllRowsEvaluable` requires
that no row produces `none`, so a failure is never silently ignored. -/
def rowIncluded (row : Fin spec.tableWidth → SqlValue) : Option Bool :=
  match evalPredicate spec eval row with
  | some truth => some truth.isTrue
  | none => none

/-- Compute the **logical** locator for a row.

For rowid tables, the locator is the rowid.  Returns `none` when the
rowid is missing (which is an evaluation failure, caught by
`AllRowsEvaluable`).

For WITHOUT ROWID tables, the logical locator is the **full** PK — all
PK column values.  This uniquely identifies the row.  The physical
B-tree record may store fewer columns in its suffix (see
`physicalSuffixColumns`), but the logical locator always carries the
complete PK. -/
def locatorOf (row : Fin spec.tableWidth → SqlValue) (rowId : Option Int64) :
    Option Locator :=
  match spec.organization with
  | .rowid _ => rowId.map .rowid
  | .withoutRowid => some (.compositePK (spec.primaryKeyColumns.map row))

/-- For WITHOUT ROWID tables, the physical index record appends only
those PK columns NOT already present in the index key with matching
collation.  This is the `isDupColumn` rule from `sqlite3.c` (line
129139): a PK column `j` with collation `C` is suppressed from the
physical suffix iff some index key column references column `j` with
the same collation name (case-insensitive).

This function computes which PK columns appear in the **physical** suffix.
The **logical** locator (`locatorOf`) always carries the full PK.

`pkMeta` must align with `spec.primaryKeyColumns`: position `i`
gives the collation and sort direction for the i-th PK column
declaration.  Returns `none` when `pkMeta.length ≠ primaryKeyColumns.length`.

For rowid tables, this function is not meaningful (the suffix is the
single rowid column). -/
def physicalSuffixColumns
    (pkMeta : List PKColumnInfo) :
    Option (List (Fin spec.tableWidth)) :=
  if pkMeta.length ≠ spec.primaryKeyColumns.length then none
  else some <|
    (spec.primaryKeyColumns.zip pkMeta).filterMap fun (pkCol, info) =>
      if spec.columns.any fun idxCol =>
        match idxCol.term with
        | .column pos =>
          pos == pkCol &&
          -- Collation match: both none (BINARY), or same name.
          -- Collation names are case-insensitive in SQLite; the caller
          -- must normalize before passing to this function.
          idxCol.collation == info.collation
        | .expression _ => false
      then none  -- suppressed: already in key with matching collation
      else some pkCol

/-- Compute the expected index entry for a single table row.

Returns:
- `some (some entry)` — the row produces this index entry
- `some none` — the row is excluded by the partial predicate
- `none` — evaluation failure (key projection failed, predicate
  evaluation failed, or missing rowid for a rowid table)

The `none` case is an error, not silent exclusion.  `AllRowsEvaluable`
requires that no row produces `none`, ensuring that `expectedEntries`
(which uses `filterMap`) never silently drops a failed row.

**Note on rowid tables and INTEGER PRIMARY KEY:** an explicit
`CREATE INDEX i ON t(id)` where `id` is an INTEGER PRIMARY KEY alias
still creates a separate B-tree with a rowid tail column.  The key
contains the column value (which equals the rowid for IPK), and the
locator is the rowid.  There is no "suppression" at the relational
level; the locator is always computed from `locatorOf`. -/
def expectedEntry (row : Fin spec.tableWidth → SqlValue) (rowId : Option Int64) :
    Option (Option IndexEntry) :=
  match rowIncluded spec eval row with
  | none => none  -- predicate evaluation failed
  | some false => some none  -- row excluded by predicate
  | some true => do
    let key ← projectedKey spec eval row
    let loc ← locatorOf spec row rowId
    pure (some { key, locator := loc })

end EntryComputation

/-! ## Index satisfaction -/

/-- A concrete index: the actual entries stored in the index B-tree. -/
structure ConcreteIndex where
  entries : List IndexEntry

/-- Expected entries derived from a table snapshot. -/
def expectedEntries {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) :
    List IndexEntry :=
  rows.filterMap fun (rowId, row) =>
    match expectedEntry spec eval row rowId with
    | some (some entry) => some entry
    | _ => none

/-! ### Row evaluation completeness -/

/-- Every row's expected-entry computation succeeds (returns `some _`,
not `none`).  When this holds, `expectedEntries.filterMap` drops only
rows excluded by the partial predicate, never silently swallowing
evaluation failures (expression errors, missing rowids). -/
def AllRowsEvaluable {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  ∀ rowId row, (rowId, row) ∈ rows → (expectedEntry spec eval row rowId).isSome

/-- All collations referenced by an index spec's columns are registered
in the collation environment.  An unknown collation is an error at
DDL time (`SQLITE_ERROR`) and at query time. -/
def CollationsRegistered {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (env : CollationEnv) : Prop :=
  ∀ col ∈ spec.columns, ∀ name ∈ col.collation, (env.compare name).isSome

/-! ### Soundness, completeness and multiplicity -/

/-- **Soundness**: every entry in the concrete index corresponds to
an expected entry.  An index with extra entries (stale or fabricated)
violates soundness. -/
def IndexSound {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  ∀ entry ∈ concrete.entries, entry ∈ expectedEntries spec eval rows

/-- **Completeness**: every expected entry appears in the concrete index. -/
def IndexComplete {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  ∀ entry ∈ expectedEntries spec eval rows, entry ∈ concrete.entries

/-- **Multiplicity**: the concrete index holds exactly the expected
entries as a multiset (permutation). -/
def IndexCorresponds {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  concrete.entries.Perm (expectedEntries spec eval rows)

/-! ### Key and locator correctness -/

/-- Every concrete entry's key portion agrees with the expected
projection of its locator's row. -/
def KeyCorrect {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (_env : CollationEnv)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  ∀ entry ∈ concrete.entries,
    ∃ (rowId : Option Int64) (row : Fin spec.tableWidth → SqlValue),
      (rowId, row) ∈ rows ∧
      projectedKey spec eval row = some entry.key ∧
      locatorOf spec row rowId = some entry.locator

/-- Every concrete entry's locator resolves to an actual table row. -/
def LocatorValid
    (concrete : ConcreteIndex)
    (rowIds : List Int64) : Prop :=
  ∀ entry ∈ concrete.entries,
    match entry.locator with
    | .rowid id => id ∈ rowIds
    | .compositePK _ => True

/-! ### Partial predicate correctness -/

/-- Included rows: entries exist for exactly the rows that satisfy
the partial predicate.  Uses `rowIncluded = some true` (not bare `true`)
to distinguish evaluated-and-included from evaluation-failed. -/
def PartialPredicateCorrect {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop :=
  (∀ pair ∈ rows, rowIncluded spec eval pair.2 = some true →
    ∃ entry ∈ concrete.entries,
      projectedKey spec eval pair.2 = some entry.key) ∧
  (∀ entry ∈ concrete.entries,
    ∃ pair ∈ rows, rowIncluded spec eval pair.2 = some true ∧
      projectedKey spec eval pair.2 = some entry.key)

/-! ### Uniqueness semantics -/

/-- Two keys conflict under the UNIQUE constraint: they are equal
under their respective collations AND every field is non-NULL.
NULLs are distinct for UNIQUE: if any key field is NULL, the entry
does not participate in uniqueness checking. -/
def keysConflict {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (env : CollationEnv)
    (key1 key2 : List SqlValue) : Bool :=
  key1.length == key2.length &&
  key1.length == spec.columns.length &&
  (zip3 key1 key2 spec.columns).all fun (v1, v2, col) =>
    match v1, v2 with
    | .null, _ | _, .null => false
    | _, _ => env.valEq col.collation v1 v2

/-- A UNIQUE index has no two entries whose key portions conflict.
An ordinary (non-UNIQUE) index trivially satisfies this. -/
def UniqueHolds {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (env : CollationEnv)
    (concrete : ConcreteIndex) : Prop :=
  spec.unique →
    concrete.entries.Pairwise fun e1 e2 =>
      keysConflict spec env e1.key e2.key = false ∨ e1.locator = e2.locator

/-! ### Full index validity -/

/-- The conjunction of all correctness conditions for an index.

**Premises:** `evaluable` and `collationsRegistered` are preconditions
that must hold before the entry-level predicates are meaningful.
`evaluable` ensures `expectedEntries.filterMap` drops only excluded rows,
not evaluation failures.  `collationsRegistered` ensures key comparison
and uniqueness checking use the declared collations, not a BINARY
fallback for an unknown name. -/
structure IndexValid {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (env : CollationEnv)
    (concrete : ConcreteIndex)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue))) : Prop where
  evaluable : AllRowsEvaluable spec eval rows
  collationsRegistered : CollationsRegistered spec env
  sound : IndexSound spec eval concrete rows
  complete : IndexComplete spec eval concrete rows
  corresponds : IndexCorresponds spec eval concrete rows
  keyCorrect : KeyCorrect spec eval env concrete rows
  uniqueHolds : UniqueHolds spec env concrete
  partialCorrect : PartialPredicateCorrect spec eval concrete rows

/-! ## DDL / constraint validity

Semantic validity (expression determinism, column bounds) is distinct
from physical format validity (schema format ≥ 4 for DESC/expressions).
Both are required for a well-formed index, but they come from different
sources: semantic from the evaluator and schema; format from the
database header. -/

/-- **Semantic** well-formedness: column references in bounds,
expressions deterministic, columns nonempty, PK references in bounds.
Independent of the physical schema format version. -/
structure IndexSpecSemValid {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr) : Prop where
  nonempty : spec.columns ≠ []
  exprDeterministic : spec.exprDeterministic eval = true
  predicateDeterministic : spec.predicateDeterministic eval = true
  columnsInBounds : ∀ col ∈ spec.columns, match col.term with
    | .column pos => pos.val < spec.tableWidth
    | .expression _ => True
  pkInBounds : ∀ col ∈ spec.primaryKeyColumns, col.val < spec.tableWidth

/-- **Format** well-formedness: the schema format version supports the
index features used (expression columns and DESC require format ≥ 4).
Independent of expression determinism or column bounds. -/
structure IndexSpecFormatValid {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (fmt : SchemaFormat) : Prop where
  exprFormatOk : spec.exprAdmissible fmt = true
  descFormatOk : spec.descAdmissible fmt = true

/-- Full DDL validity: semantic + format. -/
structure IndexSpecValid {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (fmt : SchemaFormat) : Prop where
  semantic : IndexSpecSemValid spec eval
  format : IndexSpecFormatValid spec fmt

/-! ## Counterexample structures -/

/-- A witness that an index violates soundness: an entry in the
concrete index not among expected entries. Covers physically ordered
but stale or extra entries. -/
structure SoundnessViolation where
  entry : IndexEntry
  inConcrete : Bool
  notExpected : Bool

/-- A witness that an index violates completeness: an expected entry
missing from the concrete index. -/
structure CompletenessViolation where
  entry : IndexEntry
  sourceRowId : Option Int64

/-- A witness that an index has a bad locator: an entry whose locator
does not resolve to the correct row. -/
structure LocatorViolation where
  entry : IndexEntry
  actualRow : Option (List SqlValue)
  actualKey : Option (List SqlValue)

/-- A witness of a uniqueness violation. -/
structure UniquenessViolation where
  entry1 : IndexEntry
  entry2 : IndexEntry
  conflictingKey : List SqlValue

/-! ## Ordering predicate -/

/-- Compare two values under a collation and sort direction.
Shared between key-column and PK-column comparison. -/
def compareValues (env : CollationEnv) (collation : Option String)
    (descending : Bool) (va vb : SqlValue) : Ordering :=
  match va, vb with
  | .null, .null => .eq
  | .null, _ => if descending then .gt else .lt
  | _, .null => if descending then .lt else .gt
  | _, _ =>
    let cmp := env.resolve collation va vb
    if descending then cmp.swap else cmp

/-- Zip three lists into a list of 4-tuples for column comparison. -/
def zip3Cmp {n : Nat} {Expr : Type} :
    List SqlValue → List SqlValue → List (IndexKeyColumn n Expr) →
    List (SqlValue × SqlValue × Option String × Bool)
  | a :: as, b :: bs, c :: cs =>
    (a, b, c.collation, c.descending) :: zip3Cmp as bs cs
  | _, _, _ => []

/-- Zip three lists for PK column comparison. -/
def zip3PK :
    List SqlValue → List SqlValue → List PKColumnInfo →
    List (SqlValue × SqlValue × Option String × Bool)
  | a :: as, b :: bs, c :: cs =>
    (a, b, c.collation, c.descending) :: zip3PK as bs cs
  | _, _, _ => []

/-- Compare two index entries under their column collations and
sort directions.

For rowid tables, the tie-breaker after key comparison is the integer
rowid.  For WITHOUT ROWID tables, the tie-breaker is the full composite
PK compared column-by-column using `pkMeta` (PK column collations and
sort directions).  Pass `[]` for `pkMeta` on rowid tables. -/
def compareEntries {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (env : CollationEnv)
    (pkMeta : List PKColumnInfo)
    (a b : IndexEntry) : Ordering :=
  let rec go : List (SqlValue × SqlValue × Option String × Bool) → Ordering
    | [] => .eq
    | (va, vb, coll, desc) :: rest =>
      match va, vb with
      | .null, .null => go rest
      | .null, _ => if desc then .gt else .lt
      | _, .null => if desc then .lt else .gt
      | _, _ =>
        let cmp := env.resolve coll va vb
        let cmp := if desc then cmp.swap else cmp
        match cmp with
        | .lt => .lt
        | .gt => .gt
        | .eq => go rest
  match go (zip3Cmp a.key b.key spec.columns) with
  | .lt => .lt
  | .gt => .gt
  | .eq =>
    match a.locator, b.locator with
    | .rowid ra, .rowid rb =>
      if ra.toInt < rb.toInt then .lt
      else if ra.toInt > rb.toInt then .gt
      else .eq
    | .compositePK pka, .compositePK pkb =>
      go (zip3PK pka pkb pkMeta)
    | _, _ => .eq  -- mixed locator types: ill-formed

/-- The index entries are in strictly ascending order.
`pkMeta` carries the PK column collations and sort directions for
WITHOUT ROWID composite locator tie-breaking.  Pass `[]` for rowid
tables (locator comparison uses the integer rowid). -/
def IndexOrdered {Affinity Expr : Type}
    (spec : IndexSpec Affinity Expr)
    (env : CollationEnv)
    (pkMeta : List PKColumnInfo)
    (concrete : ConcreteIndex) : Prop :=
  concrete.entries.Pairwise fun a b => compareEntries spec env pkMeta a b = .lt

end Silmaril.SQLite.Relational.Index
