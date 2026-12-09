module

public import Silmaril.Semantics.SQLite.Limits.Thms
public import Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile.Defs

/-!
# Limit Adapter for `Writable.Compile.Stmt`

Measures the `Stmt` type from `Machine.SQLite.VirtualMachine.Writable.Compile`
against `LimitProfile`. This AST is intentionally minimal — it models four
statement forms (`scan`, `insert`, `deleteRowid`, `copy`) with no expressions,
no compound SELECT, no function calls, no host parameters and no multi-table joins.
The adapter conservatively counts all table references. In `copy`
the destination contributes to that count even though the SELECT
has just one source.

## Metric mapping

| Metric              | Stmt value                                       |
|---------------------|--------------------------------------------------|
| `exprHeight`        | `none` — no expression nodes                     |
| `compoundSelectTerms` | `none` — no compound SELECT                    |
| `maxFunctionArity`  | `none` — no function calls                       |
| `joinSources`       | `some 1` for scan/insert/delete, `some 2` for copy |
| `maxHostParamIndex` | `none` — no host parameters                      |
| `projectionWidth`   | `some width` for scan/copy, `none` otherwise      |
| `insertValueCount`  | `some values.length` for insert, `none` otherwise |
| Other cardinalities | `none` — not applicable                           |

## Scope

This adapter measures the **raw AST** only. It makes no claim about
resolution, compilation or the resulting VDBE program.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits.Adapter.Compile

open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile (Stmt Literal)

/-- Measure a `Writable.Compile.Stmt`. See module docstring for the mapping. -/
def measureStmt : Stmt → FragmentMetrics
  | .scan _ width => {
      joinSources := some 1
      projectionWidth := some width
    }
  | .insert _ values => {
      joinSources := some 1
      insertValueCount := some values.length
    }
  | .deleteRowid _ _ => {
      joinSources := some 1
    }
  | .copy _ _ width => {
      joinSources := some 2
      projectionWidth := some width
    }

instance : Measurable Stmt where
  measure := measureStmt

/-- A script's metrics are the merge of its statements'. -/
def measureScript (stmts : List Stmt) : FragmentMetrics :=
  stmts.foldl (fun acc s => acc.merge (measureStmt s)) FragmentMetrics.empty

/-- Convenience: check a statement against a profile. -/
def stmtWithinLimits (stmt : Stmt) (p : LimitProfile) : Bool :=
  withinLimits (measureStmt stmt) p

/-- Convenience: check a script against a profile. -/
def scriptWithinLimits (stmts : List Stmt) (p : LimitProfile) : Bool :=
  withinLimits (measureScript stmts) p

/-- The adapter's `stmtWithinLimits` agrees with the propositional
    `WithinLimits`. -/
theorem stmtWithinLimits_iff (stmt : Stmt) (p : LimitProfile) :
    stmtWithinLimits stmt p = true ↔ WithinLimits (measureStmt stmt) p :=
  withinLimits_iff (measureStmt stmt) p

/-- For `deleteRowid`, join sources = 1 and no other metric is active,
    so it is within any profile whose join cap ≥ 1. -/
theorem deleteRowid_within {table : _} {key : _} {p : LimitProfile}
    (h : 1 ≤ p.hard.joinTableCap) :
    WithinLimits (measureStmt (Stmt.deleteRowid table key)) p := by
  unfold measureStmt WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  omega

/-- For `scan`, the only nontrivial metrics are join sources (1) and
    projection width. -/
theorem scan_within {table : _} {width : Nat} {p : LimitProfile}
    (hj : 1 ≤ p.hard.joinTableCap) (hw : width ≤ p.column) :
    WithinLimits (measureStmt (Stmt.scan table width)) p := by
  unfold measureStmt WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  exact ⟨hj, hw⟩

/-- For `insert`, the only nontrivial metrics are join sources (1) and
    insert value count. -/
theorem insert_within {table : _} {values : List Literal} {p : LimitProfile}
    (hj : 1 ≤ p.hard.joinTableCap) (hv : values.length ≤ p.column) :
    WithinLimits (measureStmt (Stmt.insert table values)) p := by
  unfold measureStmt WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  exact ⟨hj, hv⟩

/-- For `copy`, nontrivial metrics are join sources (2) and projection width. -/
theorem copy_within {source target : _} {width : Nat} {p : LimitProfile}
    (hj : 2 ≤ p.hard.joinTableCap) (hw : width ≤ p.column) :
    WithinLimits (measureStmt (Stmt.copy source target width)) p := by
  unfold measureStmt WithinLimits checkMetric
  simp only [decide_eq_true_eq, and_true, true_and]
  exact ⟨hj, hw⟩

end Silmaril.SQLite.Limits.Adapter.Compile
