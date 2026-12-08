module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-!
# Concrete adapter theorems

Proved (standard axioms):

* `shellPipeline_parse_error`: parse failure gives a `PipelineError.parse`.
* `shellPipeline_parse_ok_interp_ok`: when both parse and interpret succeed,
  the pipeline succeeds.
* `shellPipeline_parse_ok_interp_error`: when parse succeeds but interpret
  fails, the pipeline returns an interpret error.
* `shellCompiler_total`: the shell compiler never errors (error type is `PEmpty`).
* `shellPipeline_coverage_of`: coverage from any successful parse witness.
* `scanOnlyParser_wider_excludes`: the full shell narrow parser is wider.

Note: `Shell.parse?` performs string operations (`String.toLower`, `replace`,
`splitOn`) that are opaque native functions in the Lean kernel. Coverage
requires a parse hypothesis because the kernel cannot reduce these operations.
No `native_decide` or new axioms are introduced.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler

-- ============================================================
-- § 1. Pipeline decomposition
-- ============================================================

/-- When the shell parser rejects the input, the pipeline returns a parse error. -/
theorem shellPipeline_parse_error
    (table : Vdbe.Table) (text : String)
    (h : Shell.parse? text = none) :
    pipeline shellParser shellCompiler shellInterpreter () table text =
      .error (.parse .unrecognized) := by
  have hparse : shellParser.parse text = .error .unrecognized := by
    simp only [shellParser]; rw [h]
  simp only [pipeline]; rw [hparse]

/-- When parse succeeds and the interpreter succeeds, the pipeline succeeds. -/
theorem shellPipeline_parse_ok_interp_ok
    (table : Vdbe.Table) (text : String) (query : Shell.Query)
    (result : Shell.Result)
    (hp : Shell.parse? text = some query)
    (hi : shellInterpreter.interpret table
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .ok result) :
    pipeline shellParser shellCompiler shellInterpreter () table text =
      .ok result := by
  have hparse : shellParser.parse text = .ok query := by
    simp only [shellParser]; rw [hp]
  have hcompile : shellCompiler.compile () query =
      .ok (⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ : ShellCode) := by
    rfl
  simp only [pipeline]
  rw [hparse]; simp only; rw [hcompile]; simp only; rw [hi]

/-- When parse succeeds but the interpreter fails, the pipeline returns an interpret error. -/
theorem shellPipeline_parse_ok_interp_error
    (table : Vdbe.Table) (text : String) (query : Shell.Query)
    (e : ShellInterpError)
    (hp : Shell.parse? text = some query)
    (hi : shellInterpreter.interpret table
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .error e) :
    pipeline shellParser shellCompiler shellInterpreter () table text =
      .error (.interpret e) := by
  have hparse : shellParser.parse text = .ok query := by
    simp only [shellParser]; rw [hp]
  have hcompile : shellCompiler.compile () query =
      .ok (⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ : ShellCode) := by
    rfl
  simp only [pipeline]
  rw [hparse]; simp only; rw [hcompile]; simp only; rw [hi]

-- ============================================================
-- § 2. Compiler totality
-- ============================================================

/-- The shell compiler always succeeds: its error type is `PEmpty`. -/
theorem shellCompiler_total (catalog : ShellCatalog) (query : Shell.Query) :
    ∃ code, shellCompiler.compile catalog query = .ok code :=
  ⟨_, rfl⟩

-- ============================================================
-- § 3. Non-vacuous accepted-form coverage
-- ============================================================

/-- Coverage: given any successfully parsed query, the pipeline accepts it
on the empty table. The compiler always succeeds (`PEmpty` error type) and
the interpreter succeeds on the empty-table scan.

The parse hypothesis is needed because `Shell.parse?` involves native string
operations (`String.toLower`, `replace`, `splitOn`) that the Lean kernel cannot
reduce. -/
theorem shellPipeline_coverage_of
    {text : String} {query : Shell.Query}
    (hp : Shell.parse? text = some query)
    (hi : shellInterpreter.interpret (BTree.Query.ReadModel.ofList [])
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .ok
        ⟨query.columns.map Shell.Column.name, []⟩) :
    AcceptedFormCoverage shellParser shellCompiler shellInterpreter () :=
  ⟨_, _, _, shellPipeline_parse_ok_interp_ok _ _ _ _ hp hi⟩

-- ============================================================
-- § 4. Narrow parser refinement
-- ============================================================

/-- The full shell narrow parser is wider: when it recognizes a text,
the scan-only parser either agrees or returns `none` (not a syntax error). -/
theorem scanOnlyParser_wider_excludes :
    NarrowParserWider scanOnlyParser shellNarrowParser := by
  intro text h
  simp only [scanOnlyParser, shellNarrowParser] at h ⊢
  rw [h]

end Silmaril.Machine.SQLite.Compiler.Adapter

