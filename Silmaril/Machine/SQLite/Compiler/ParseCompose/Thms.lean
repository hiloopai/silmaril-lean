module

public import Silmaril.Machine.SQLite.Compiler.ParseCompose.Defs
public import Silmaril.Semantics.Relational.ParseCompose.Thms
public import Silmaril.Machine.SQLite.Compiler.Adapter.Thms

/-!
# Concrete parse composition theorems for the shell adapter

Proved (all axiom-free unless noted):

**Classification (§ 1):**
* `shellStmtParser_some`: parse success maps to `ParseOutcome.ok`.
* `shellStmtParser_none`: parse failure maps to `ParseOutcome.ub`.
* `shellExplicitQuery_some`: on parse success, the explicit query is
  `Explicit.defined` with the relational evaluation.
* `shellExplicitQuery_none`: on parse failure, the explicit query is
  `Explicit.undefined` (UB).

**Collapse compatibility (§ 2):**
* `shellExplicitQuery_collapse_eq`: collapse of the explicit query equals
  the catastrophic query at every input.

**Coverage (§ 3):**
* `shellStmtParser_no_miss`: the shell parser never produces `.miss`.

**Narrow parser compatibility (§ 4):**
* `shellStmtParser_eq_ofNarrow`: the shell statement parser is exactly
  `StmtParser.ofNarrow` applied to the shell narrow parser.

The shell parser has `E = PEmpty`, so the success-only and error-preserving
compositions coincide: there are no errors to preserve or drop. The generic
error-preserving theorems (§ 9–12 in the Semantics header) apply directly
when instantiated at `E := PEmpty`.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.ParseCompose

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler
open Silmaril.Relational.ParseCompose
open Silmaril.Relational.UB

-- ============================================================
-- § 1. Classification equations
-- ============================================================

/-- When the shell parser succeeds, the statement parser produces `.ok`. -/
theorem shellStmtParser_some {text : String} {query : Shell.Query}
    (h : Shell.parse? text = some query) :
    shellStmtParser.parse text = .ok query := by
  simp [shellStmtParser, StmtParser.ofNarrow, Adapter.shellNarrowParser, h]

/-- When the shell parser fails, the statement parser produces `.ub`. -/
theorem shellStmtParser_none {text : String}
    (h : Shell.parse? text = none) :
    shellStmtParser.parse text = .ub "unspecified" := by
  simp [shellStmtParser, StmtParser.ofNarrow, Adapter.shellNarrowParser, h]

/-- On parse success, the explicit query (success-only projection) is
defined with the relational evaluation as its result set. -/
theorem shellExplicitQuery_some {text : String} {query : Shell.Query}
    (table : Vdbe.Table)
    (h : Shell.parse? text = some query) :
    shellExplicitQuery table text =
      Explicit.defined {Adapter.relationalEval table query} := by
  unfold shellExplicitQuery StmtParser.toExplicitQuery
  rw [shellStmtParser_some h]
  rfl

/-- On parse failure, the explicit query signals UB. -/
theorem shellExplicitQuery_none {text : String}
    (table : Vdbe.Table)
    (h : Shell.parse? text = none) :
    shellExplicitQuery table text =
      Explicit.undefined ⟨"unspecified"⟩ := by
  unfold shellExplicitQuery StmtParser.toExplicitQuery
  rw [shellStmtParser_none h]
  rfl

-- ============================================================
-- § 2. Collapse compatibility
-- ============================================================

/-- Collapse of the explicit query equals the catastrophic query at every
input. -/
theorem shellExplicitQuery_collapse_eq (table : Vdbe.Table) (text : String) :
    (shellExplicitQuery table text).collapse =
      shellCatastrophicQuery table text := by
  unfold shellExplicitQuery shellCatastrophicQuery
    StmtParser.toExplicitQuery StmtParser.toCatastrophicQuery
  exact ParseOutcome.toExplicit_collapse_eq_toCatastrophic
    (shellStmtParser.parse text) (eval := shellEvalSet table)
    (ubReason := fun reason => PLift.up reason)

-- ============================================================
-- § 3. Coverage: no miss outcomes
-- ============================================================

/-- The shell statement parser never produces `.miss`: it comes from
`ofNarrow`, which maps `none` to `.ub`, not `.miss`. -/
theorem shellStmtParser_no_miss (text : String) :
    (shellStmtParser.parse text) ≠ .miss := by
  simp [shellStmtParser, StmtParser.ofNarrow, Adapter.shellNarrowParser]
  cases Shell.parse? text <;> simp

-- ============================================================
-- § 4. Narrow parser compatibility
-- ============================================================

/-- The shell statement parser is exactly the narrow lift. -/
theorem shellStmtParser_eq_ofNarrow :
    shellStmtParser = StmtParser.ofNarrow Adapter.shellNarrowParser := rfl

end Silmaril.Machine.SQLite.Compiler.ParseCompose
