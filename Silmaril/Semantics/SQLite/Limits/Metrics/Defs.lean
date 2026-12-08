module

public import Silmaril.Semantics.SQLite.Limits.Defs

/-!
# Fragment Metrics: AST-Measurable Size Properties

Metrics that can be computed from a parsed AST fragment, prior to
resolution, compilation or execution. Each metric corresponds to a
documented SQLite limit category or hard-coded constant.

## Metric classification

**AST-decidable** (measured here):
* `exprHeight` — maximum expression tree depth. Caveat: SQLite counts
  depth *after* parenthesis removal and expression rewrites during
  name resolution (`src/resolve.c`). The raw AST height is an upper
  bound on the post-resolution depth, not an exact match. The checked
  predicate names this "raw expression height".
* `compoundSelectTerms` — number of SELECT terms in a compound
  (UNION / INTERSECT / EXCEPT / UNION ALL). Exactly matches
  `SQLITE_LIMIT_COMPOUND_SELECT`.
* `maxFunctionArity` — maximum argument count across all function
  calls in the fragment. Exactly matches `SQLITE_LIMIT_FUNCTION_ARG`.
* `joinSources` — number of source tables in a single FROM clause.
  Checked against the hard `BMS` cap (64), not `sqlite3_limit()`.
  Rule: each comma-join or explicit JOIN adds one source; subqueries
  that are flattenable may or may not count, so this is the syntactic
  source count.
* `maxHostParamIndex` — maximum resolved host-parameter index
  (`?NNN`, `:name` after resolution, `$name` after resolution).
  Positional `?` parameters are numbered sequentially by the parser;
  the index is the final resolved value. Exactly matches
  `SQLITE_LIMIT_VARIABLE_NUMBER`.

**Per-context column/list cardinality** — the number of items in a
positional list, measured per applicable context rather than a single
global count:
* `projectionWidth` — number of result columns in a SELECT (after
  `*` expansion; raw AST counts only explicit items, noting the star
  caveat).
* `groupByCount` — number of GROUP BY terms.
* `orderByCount` — number of ORDER BY terms.
* `insertValueCount` — number of values in an INSERT VALUES row.
* `updateSetCount` — number of SET clauses in an UPDATE.

Each cardinality is checked against `SQLITE_LIMIT_COLUMN` per its
context.

**Not AST-decidable** (recorded in `LimitProfile` but not measured):
sql-length bytes, VDBE opcode count, value/BLOB/row byte length,
LIKE/GLOB pattern byte length, trigger recursion depth, attached
database count, worker threads. See `Defs.lean` for documentation.

## `FragmentMetrics`

A structure of `Option Nat` fields: `none` means the metric is not
applicable to this fragment (e.g. `compoundSelectTerms` for a simple
SELECT). The `WithinLimits` predicate checks each `some` value against
the corresponding limit.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

/-- Measured size properties of an AST fragment. `none` means the
    metric is not applicable (the fragment doesn't have that feature).
    `some n` is an inclusive count or depth. -/
structure FragmentMetrics where
  /-- Raw expression tree height (max depth of nested Expr nodes).
      Approximation: may exceed post-resolution depth due to parenthesis
      and rewrite flattening. See module docstring. -/
  exprHeight : Option Nat := none
  /-- Number of SELECT terms in a compound SELECT. -/
  compoundSelectTerms : Option Nat := none
  /-- Maximum function argument count across all calls. -/
  maxFunctionArity : Option Nat := none
  /-- Number of source tables in a single FROM clause. -/
  joinSources : Option Nat := none
  /-- Maximum resolved host-parameter index (?NNN). -/
  maxHostParamIndex : Option Nat := none
  /-- Projection width (result columns); star expansion caveat. -/
  projectionWidth : Option Nat := none
  /-- GROUP BY term count. -/
  groupByCount : Option Nat := none
  /-- ORDER BY term count. -/
  orderByCount : Option Nat := none
  /-- INSERT VALUES row width. -/
  insertValueCount : Option Nat := none
  /-- UPDATE SET clause count. -/
  updateSetCount : Option Nat := none
  deriving DecidableEq, Repr

/-- All metrics not applicable: the trivially empty fragment. -/
def FragmentMetrics.empty : FragmentMetrics := {}

/-- Check one `Option Nat` metric against an inclusive bound:
    `none` (not applicable) always passes; `some n` requires `n ≤ bound`. -/
def checkMetric (metric : Option Nat) (bound : Nat) : Bool :=
  match metric with
  | none => true
  | some n => n ≤ bound

/-- `WithinLimits m p` holds when every applicable metric in `m` is
    within the corresponding limit of profile `p`.

    * Expression height ≤ `exprDepth`
    * Compound SELECT terms ≤ `compoundSelect`
    * Function arity ≤ `functionArg`
    * Join sources ≤ `hard.joinTableCap`
    * Host parameter index ≤ `variableNumber`
    * All column cardinalities ≤ `column` -/
def WithinLimits (m : FragmentMetrics) (p : LimitProfile) : Prop :=
  checkMetric m.exprHeight p.exprDepth = true ∧
  checkMetric m.compoundSelectTerms p.compoundSelect = true ∧
  checkMetric m.maxFunctionArity p.functionArg = true ∧
  checkMetric m.joinSources p.hard.joinTableCap = true ∧
  checkMetric m.maxHostParamIndex p.variableNumber = true ∧
  checkMetric m.projectionWidth p.column = true ∧
  checkMetric m.groupByCount p.column = true ∧
  checkMetric m.orderByCount p.column = true ∧
  checkMetric m.insertValueCount p.column = true ∧
  checkMetric m.updateSetCount p.column = true

instance (m : FragmentMetrics) (p : LimitProfile) : Decidable (WithinLimits m p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Executable checker: returns `true` iff `WithinLimits m p`. -/
def withinLimits (m : FragmentMetrics) (p : LimitProfile) : Bool :=
  checkMetric m.exprHeight p.exprDepth &&
  checkMetric m.compoundSelectTerms p.compoundSelect &&
  checkMetric m.maxFunctionArity p.functionArg &&
  checkMetric m.joinSources p.hard.joinTableCap &&
  checkMetric m.maxHostParamIndex p.variableNumber &&
  checkMetric m.projectionWidth p.column &&
  checkMetric m.groupByCount p.column &&
  checkMetric m.orderByCount p.column &&
  checkMetric m.insertValueCount p.column &&
  checkMetric m.updateSetCount p.column

/-- Forward: `withinLimits` true implies `WithinLimits`. -/
theorem withinLimits_true {m : FragmentMetrics} {p : LimitProfile}
    (h : withinLimits m p = true) : WithinLimits m p := by
  unfold withinLimits at h
  -- `&&` is left-associative, so we peel from the right
  have band {a b : Bool} (hab : (a && b) = true) : a = true ∧ b = true := by
    cases a <;> simp_all
  have ⟨r, h10⟩ := band h
  have ⟨r, h9⟩  := band r
  have ⟨r, h8⟩  := band r
  have ⟨r, h7⟩  := band r
  have ⟨r, h6⟩  := band r
  have ⟨r, h5⟩  := band r
  have ⟨r, h4⟩  := band r
  have ⟨r, h3⟩  := band r
  have ⟨h1, h2⟩ := band r
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- Reverse: `WithinLimits` implies `withinLimits` true. -/
theorem of_withinLimits {m : FragmentMetrics} {p : LimitProfile}
    (h : WithinLimits m p) : withinLimits m p = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [withinLimits, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.and_self]

/-- Reflection: `withinLimits` agrees with `WithinLimits`. -/
theorem withinLimits_iff (m : FragmentMetrics) (p : LimitProfile) :
    withinLimits m p = true ↔ WithinLimits m p :=
  ⟨withinLimits_true, of_withinLimits⟩

/-- The bounded subtype: fragments whose metrics are within a profile. -/
def BoundedFragment (p : LimitProfile) := { m : FragmentMetrics // WithinLimits m p }

/-- The empty fragment is within any profile. -/
theorem WithinLimits.empty (p : LimitProfile) :
    WithinLimits FragmentMetrics.empty p := by
  simp [WithinLimits, FragmentMetrics.empty, checkMetric]

/-- Convenience: bounded empty fragment for any profile. -/
def BoundedFragment.empty (p : LimitProfile) : BoundedFragment p :=
  ⟨.empty, WithinLimits.empty p⟩

/-- Merge two fragments by taking the maximum of each applicable metric.
    This models composition: a compound statement's metrics are the
    pointwise max of its parts'. -/
def FragmentMetrics.merge (a b : FragmentMetrics) : FragmentMetrics where
  exprHeight := mergeOpt a.exprHeight b.exprHeight
  compoundSelectTerms := mergeOpt a.compoundSelectTerms b.compoundSelectTerms
  maxFunctionArity := mergeOpt a.maxFunctionArity b.maxFunctionArity
  joinSources := mergeOpt a.joinSources b.joinSources
  maxHostParamIndex := mergeOpt a.maxHostParamIndex b.maxHostParamIndex
  projectionWidth := mergeOpt a.projectionWidth b.projectionWidth
  groupByCount := mergeOpt a.groupByCount b.groupByCount
  orderByCount := mergeOpt a.orderByCount b.orderByCount
  insertValueCount := mergeOpt a.insertValueCount b.insertValueCount
  updateSetCount := mergeOpt a.updateSetCount b.updateSetCount
where
  mergeOpt : Option Nat → Option Nat → Option Nat
    | none, b => b
    | a, none => a
    | some a, some b => some (max a b)

/-- A type class for AST types that can produce `FragmentMetrics`. -/
class Measurable (α : Type) where
  measure : α → FragmentMetrics

/-- A measured value that witnesses its own bounds. -/
structure Measured (p : LimitProfile) (α : Type) [Measurable α] where
  val : α
  within : WithinLimits (Measurable.measure val) p

end Silmaril.SQLite.Limits
