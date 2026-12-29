module

public import Silmaril.Semantics.SQLite.SQL.Scope.Defs
import Silmaril.Semantics.SQLite.SQL.Name.Thms

/-! # Scope embedding and projection laws

Widening then narrowing recovers the original reference. Widening from table
scope to multi-database scope factors through database scope. These hold at
the name level; the AST-level lifts (structural traversals applying these
pointwise) will be proved once the AST map traversals land. -/

@[expose] public section

namespace Silmaril.SQLite.SQL.Scope

variable {db tbl col : Type}

-- ============================================================
-- § 1. Widening→narrowing round-trips
-- ============================================================

/-- Widening table→database then narrowing back recovers the original. -/
theorem widenRefTableToDb_narrowDbToTable :
    ∀ (c : col), Scope.narrowRefDbToTable (Scope.widenRefTableToDb tbl col c) = some c
  | _ => rfl

/-- Widening database→multi then narrowing back recovers the original. -/
theorem widenRefDbToMulti_narrowMultiToDb :
    ∀ (r : TableQual tbl col),
      Scope.narrowRefMultiToDb (Scope.widenRefDbToMulti db tbl col r) = some r
  | .col _ => rfl
  | .qual _ _ => rfl

/-- Widening table→multi then narrowing back recovers the original. -/
theorem widenRefTableToMulti_narrowMultiToTable :
    ∀ (c : col), Scope.narrowRefMultiToTable (Scope.widenRefTableToMulti db tbl col c) = some c
  | _ => rfl

/-- Widening table-reference then narrowing back recovers the original. -/
theorem widenTableRefDbToMulti_narrowMultiToDb :
    ∀ (t : tbl), Scope.narrowTableRefMultiToDb (Scope.widenTableRefDbToMulti db tbl t) = some t
  | _ => rfl

-- ============================================================
-- § 2. Widening composition (table → db → multi = table → multi)
-- ============================================================

/-- Widening from table to multi factors through database scope. -/
theorem widenRef_comp_tableToDb_dbToMulti :
    ∀ (c : col),
      Scope.widenRefDbToMulti db tbl col (Scope.widenRefTableToDb tbl col c) =
      Scope.widenRefTableToMulti db tbl col c
  | _ => rfl

end Silmaril.SQLite.SQL.Scope
