module

public import Silmaril.Semantics.SQLite.Relational.Access.Symbol.Thms

/-!
# Checked examples for symbol footprints

§ 1. Scalar function: `SELECT abs(x) FROM t`
§ 2. Aggregate over scalar: `SELECT sum(f(x)) FROM t`
§ 3. Aggregate with explicit collation: `SELECT sum(f(x)) FROM t ORDER BY y COLLATE NOCASE`
§ 4. Window function: `SELECT row_number() OVER (ORDER BY x) FROM t`
§ 5. Binary operator: `SELECT a + b FROM t`
§ 6. Implicit collation: `SELECT * FROM t ORDER BY name`
§ 7. Transport under signature map (rename UDF)
§ 8. Cross-clause combinators: projection, WHERE, GROUP BY, HAVING, ORDER BY
§ 9. INSERT with function in value expression
§ 10. UPDATE with operator in SET and predicate
§ 11. Transport identity round-trip and union distribution
§ 12. Set view (`hasSym`): membership, negation, union, transport
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Symbol.Examples

open Silmaril.SQLite.Relational.Symbol

-- ============================================================
-- § 1. Scalar function: SELECT abs(x) FROM t
-- ============================================================

/-- `abs` is a built-in scalar function with arity 1. -/
private def absCall : SymbolFootprint := scalarCall "abs" 1

example : absCall.uses.length = 1 := rfl

example : absCall.hasKind .scalar = true := rfl

example : absCall.hasKind .aggregate = false := rfl

-- ============================================================
-- § 2. Aggregate over scalar: SELECT sum(f(x)) FROM t
--
-- `sum` aggregates over `f(x)` where `f` is a scalar UDF.
-- The footprint has three symbols: `sum`, `f`, and the
-- implicit nesting traverses `f`'s argument.
-- ============================================================

/-- `f` is a user-defined scalar function with arity 1. -/
private def fCall : SymbolFootprint := scalarCall "f" 1

/-- `sum(f(x))`: aggregate `sum` whose argument's footprint includes `f`. -/
private def sumOfF : SymbolFootprint :=
  functionWithArgs (aggregateCall "sum" 1) [fCall]

example : sumOfF.uses.length = 2 := rfl

/-- The footprint contains both `sum` (aggregate) and `f` (scalar). -/
example : sumOfF.hasKind .aggregate = true := rfl

example : sumOfF.hasKind .scalar = true := rfl

/-- Symbol names are `sum` and `f`. -/
example : sumOfF.symbols.map (·.name) = ["sum", "f"] := rfl

-- ============================================================
-- § 3. `SELECT sum(f(x)) FROM t ORDER BY y COLLATE NOCASE`
--
-- Full example: aggregate over scalar function, with an explicit
-- collation on the ORDER BY clause.
-- ============================================================

/-- The ORDER BY clause uses `COLLATE NOCASE` explicitly. -/
private def orderByCollation : SymbolFootprint := explicitCollation "NOCASE"

/-- Combined footprint for the full statement. -/
private def sumFWithCollation : SymbolFootprint :=
  selectFootprint
    (projections := sumOfF)
    (orderBy := orderByCollation)

example : sumFWithCollation.uses.length = 3 := rfl

/-- Three distinct symbol kinds present. -/
example : sumFWithCollation.hasKind .aggregate = true := rfl
example : sumFWithCollation.hasKind .scalar = true := rfl
example : sumFWithCollation.hasKind .collation = true := rfl

/-- The collation is explicit, not implicit or default. -/
example : (sumFWithCollation.collations).explicits.uses.length = 1 := rfl

/-- Extract the collation name. -/
example : (sumFWithCollation.collations).symbolNames = ["NOCASE"] := rfl

/-- Extract the aggregate name. -/
example : (sumFWithCollation.aggregates).symbolNames = ["sum"] := rfl

/-- Extract the scalar name. -/
example : (sumFWithCollation.scalars).symbolNames = ["f"] := rfl

-- ============================================================
-- § 4. Window function: SELECT row_number() OVER (ORDER BY x) FROM t
-- ============================================================

/-- `row_number()` with arity 0, plus an ORDER BY collation in the window. -/
private def windowEx : SymbolFootprint :=
  windowWithClauses
    (windowCall "row_number" 0)
    (args := [])
    (orderBy := defaultCollation "BINARY")

example : windowEx.uses.length = 2 := rfl
example : windowEx.hasKind .window = true := rfl
example : windowEx.hasKind .collation = true := rfl

/-- The collation is a default, not explicit. -/
example : (windowEx.collations).defaults.uses.length = 1 := rfl
example : (windowEx.collations).explicits.isEmpty = true := rfl

-- ============================================================
-- § 5. Binary operator: SELECT a + b FROM t
-- ============================================================

private def addOp : SymbolFootprint := binaryOp "+"

example : addOp.hasKind .operator = true := rfl
example : addOp.uses.length = 1 := rfl

-- ============================================================
-- § 6. Implicit collation: SELECT * FROM t ORDER BY name
--
-- When no COLLATE is specified, the column's declared collation
-- or the default BINARY applies implicitly.
-- ============================================================

private def implicitOrder : SymbolFootprint :=
  implicitCollation "BINARY" "column default collation"

example : implicitOrder.hasKind .collation = true := rfl

/-- The collation is implicit, not explicit. -/
example : implicitOrder.explicits.isEmpty = true := rfl
example : implicitOrder.implicits.uses.length = 1 := rfl

-- ============================================================
-- § 7. Transport: rename UDF `f` to `g`
-- ============================================================

/-- A signature map that renames `f` to `g`. -/
private def renameF : SignatureMap :=
  .renameFn fun name => if name == "f" then "g" else name

/-- After transport, `f` becomes `g` but `sum` is unchanged. -/
private def renamedSumOfF : SymbolFootprint := sumOfF.transport renameF

example : renamedSumOfF.symbols.map (·.name) = ["sum", "g"] := rfl

/-- Transport preserves the number of uses. -/
example : renamedSumOfF.uses.length = sumOfF.uses.length := rfl

/-- Transport preserves resolution. -/
example : (renamedSumOfF.uses.map (·.resolution)) = (sumOfF.uses.map (·.resolution)) := rfl

-- ============================================================
-- § 8. Cross-clause combinators
--
-- SELECT count(x), avg(y)
-- FROM t
-- WHERE x > 0
-- GROUP BY z
-- HAVING count(x) > 1
-- ORDER BY avg(y) DESC
-- ============================================================

private def crossClauseEx : SymbolFootprint :=
  selectFootprint
    (projections := aggregateCall "count" 1 ++ aggregateCall "avg" 1)
    (whereClause := binaryOp ">")
    (groupBy := defaultCollation "BINARY")
    (having := aggregateCall "count" 1 ++ binaryOp ">")
    (orderBy := aggregateCall "avg" 1 ++ defaultCollation "BINARY")

/-- Total symbol uses across all clauses. -/
example : crossClauseEx.uses.length = 9 := rfl

/-- Aggregate appearances (count twice—projection and HAVING—plus avg twice). -/
example : crossClauseEx.aggregates.uses.length = 4 := rfl

/-- Operator appearances (> in WHERE and HAVING). -/
example : crossClauseEx.operators.uses.length = 2 := rfl

/-- Collation appearances (GROUP BY default and ORDER BY default). -/
example : crossClauseEx.collations.uses.length = 2 := rfl

-- ============================================================
-- § 9. INSERT with function in value expression
--
-- INSERT INTO t (name) VALUES (upper(?))
-- ============================================================

private def insertFnEx : SymbolFootprint := scalarCall "upper" 1

example : insertFnEx.hasKind .scalar = true := rfl
example : insertFnEx.uses.length = 1 := rfl

-- ============================================================
-- § 10. UPDATE with operator in SET and predicate
--
-- UPDATE t SET counter = counter + 1 WHERE id = ?
-- ============================================================

private def updateFnEx : SymbolFootprint :=
  binaryOp "+" ++ binaryOp "="

example : updateFnEx.operators.uses.length = 2 := rfl
example : updateFnEx.symbolNames = ["+", "="] := rfl

-- ============================================================
-- § 11. Transport identity round-trip
-- ============================================================

/-- Transport along identity is the identity. -/
example : sumFWithCollation.transport .id = sumFWithCollation :=
  SymbolFootprint.transport_id _

/-- Transport distributes over union. -/
example : (sumOfF ++ orderByCollation).transport renameF =
    sumOfF.transport renameF ++ orderByCollation.transport renameF :=
  SymbolFootprint.transport_union _ _ _

-- ============================================================
-- § 12. Set view (hasSym): membership, negation, union, transport
--
-- The set view projects away occurrence order, multiplicity and
-- resolution provenance, giving the caller's primary query:
-- "does the statement depend on this symbol?"
-- ============================================================

/-- `sum` is in the footprint (set-level, independent of resolution). -/
example : sumFWithCollation.hasSym ⟨"sum", .aggregate, .fixed 1⟩ := by decide

/-- `f` is in the footprint. -/
example : sumFWithCollation.hasSym ⟨"f", .scalar, .fixed 1⟩ := by decide

/-- `NOCASE` collation is in the footprint. -/
example : sumFWithCollation.hasSym ⟨"NOCASE", .collation, .unresolved⟩ := by decide

/-- `+` operator is NOT in the footprint. -/
example : ¬ sumFWithCollation.hasSym ⟨"+", .operator, .fixed 2⟩ := by decide

/-- Set-level union: `sum` is in the left part. -/
example : (sumOfF ++ orderByCollation).hasSym ⟨"sum", .aggregate, .fixed 1⟩ :=
  (SymbolFootprint.hasSym_union ..).mpr (Or.inl (by decide))

/-- Set-level union: `NOCASE` is in the right part. -/
example : (sumOfF ++ orderByCollation).hasSym ⟨"NOCASE", .collation, .unresolved⟩ :=
  (SymbolFootprint.hasSym_union ..).mpr (Or.inr (by decide))

/-- After transport, the renamed symbol `g` is in the set. -/
example : renamedSumOfF.hasSym ⟨"g", .scalar, .fixed 1⟩ := by decide

/-- After transport, the original name `f` is gone from the set. -/
example : ¬ renamedSumOfF.hasSym ⟨"f", .scalar, .fixed 1⟩ := by decide

/-- `symbolIds` has 3 entries (one per distinct symbol). -/
example : sumFWithCollation.symbolIds.length = 3 := rfl

/-- `symbolIds` faithfully represents `hasSym`. -/
example : (⟨"sum", .aggregate, .fixed 1⟩ : SymbolId) ∈ sumFWithCollation.symbolIds :=
  (SymbolFootprint.mem_symbolIds_iff ..).mpr (by decide)

end Silmaril.SQLite.Relational.Symbol.Examples
