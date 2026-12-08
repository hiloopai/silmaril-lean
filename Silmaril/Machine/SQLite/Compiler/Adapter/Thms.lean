module

public import Silmaril.Machine.SQLite.Compiler.Adapter.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-!
# Concrete adapter theorems (read-only SELECT on fixed sample table)

Proved (only standard axioms: `propext`, `Classical.choice`, `Quot.sound`):

**AST-level (compile→interpret, no parse step):**

* `shellPipelineFromAST_interp_ok`: when the interpreter succeeds,
  the AST-level pipeline succeeds.
* `shellPipelineFromAST_interp_error`: when the interpreter fails,
  the AST-level pipeline returns an interpret error.
* `shellCompiler_total`: the shell compiler never errors (`PEmpty`).
* `shellPipelineFromAST_coverage_of`: one existential coverage witness
  at the AST level (no parse hypothesis needed for the existential, but
  the interpreter hypothesis is required because `Vdbe.run` involves
  non-trivial computation).

**Text-level (parse→compile→interpret):**

* `shellPipeline_parse_error`: parse failure → `PipelineError.parse`.
* `shellPipeline_parse_ok_interp_ok`: parse + interpret success → pipeline
  success.
* `shellPipeline_parse_ok_interp_error`: parse ok + interpret fail →
  `PipelineError.interpret`.
* `shellPipeline_coverage_of`: one conditional coverage witness (parse
  hypothesis needed—`Shell.parse?` uses native string ops the kernel
  cannot reduce).

**Narrow parser refinement:**

* `scanOnlyParser_wider_excludes`: the full shell narrow parser is wider
  than the scan-only parser.

Note: `Shell.parse?` performs string operations (`String.toLower`, `replace`,
`splitOn`) that are opaque native functions in the Lean kernel. Text-level
coverage requires a parse hypothesis because the kernel cannot reduce these
operations. No `native_decide` or new axioms are introduced.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Compiler.Adapter

open Silmaril.Formats.Sqlite
open Silmaril.SQLite.Relational.Compiler

-- ============================================================
-- § 1. AST-level pipeline decomposition
-- ============================================================

/-- At the AST level, when the interpreter succeeds, the pipeline succeeds.
The shell compiler always succeeds (`PEmpty` error type), so the AST pipeline
reduces to the interpret step. -/
theorem shellPipelineFromAST_interp_ok
    (table : Vdbe.Table) (query : Shell.Query)
    (result : Shell.Result)
    (hi : shellInterpreter.interpret table
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .ok result) :
    pipelineFromAST shellCompiler shellInterpreter () table query = .ok result := by
  simp only [pipelineFromAST, shellCompiler]; rw [hi]

/-- At the AST level, when the interpreter fails, the pipeline returns an
interpret error. -/
theorem shellPipelineFromAST_interp_error
    (table : Vdbe.Table) (query : Shell.Query)
    (e : ShellInterpError)
    (hi : shellInterpreter.interpret table
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .error e) :
    pipelineFromAST shellCompiler shellInterpreter () table query =
      .error (.inr e) := by
  simp only [pipelineFromAST, shellCompiler]; rw [hi]

-- ============================================================
-- § 2. Compiler totality
-- ============================================================

/-- The shell compiler always succeeds: its error type is `PEmpty`. -/
theorem shellCompiler_total (catalog : ShellCatalog) (query : Shell.Query) :
    ∃ code, shellCompiler.compile catalog query = .ok code :=
  ⟨_, rfl⟩

-- ============================================================
-- § 3. AST-level coverage
-- ============================================================

/-- One existential coverage witness at the AST level: given a query and
an interpreter success witness, the AST pipeline accepts it. No parse
hypothesis is needed at this level—the query AST is given directly.

The interpreter hypothesis is required because `Vdbe.run` involves
non-trivial computation the kernel cannot fully reduce for all inputs. -/
theorem shellPipelineFromAST_coverage_of
    {query : Shell.Query} {table : Vdbe.Table} {result : Shell.Result}
    (hi : shellInterpreter.interpret table
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .ok result) :
    AcceptedFormCoverageAST shellCompiler shellInterpreter () :=
  ⟨_, _, _, shellPipelineFromAST_interp_ok _ _ _ hi⟩

-- ============================================================
-- § 4. Text-level pipeline decomposition
-- ============================================================

/-- When the shell parser rejects the input, the text-level pipeline returns
a parse error. -/
theorem shellPipeline_parse_error
    (table : Vdbe.Table) (text : String)
    (h : Shell.parse? text = none) :
    pipeline shellParser shellCompiler shellInterpreter () table text =
      .error (.parse .unrecognized) := by
  have hparse : shellParser.parse text = .error .unrecognized := by
    simp only [shellParser]; rw [h]
  simp only [pipeline]; rw [hparse]

/-- When parse succeeds and the interpreter succeeds, the text-level pipeline
succeeds. Delegates to the AST-level `shellPipelineFromAST_interp_ok`. -/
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
  have hast := shellPipelineFromAST_interp_ok table query result hi
  simp only [pipeline]; rw [hparse]; simp only; rw [hast]

/-- When parse succeeds but the interpreter fails, the text-level pipeline
returns an interpret error. -/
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
  have hast := shellPipelineFromAST_interp_error table query e hi
  simp only [pipeline]; rw [hparse]; simp only; rw [hast]

-- ============================================================
-- § 5. Text-level coverage
-- ============================================================

/-- One conditional text-level coverage witness: given a successful parse
and a successful interpret, the text-level pipeline accepts the input.

The parse hypothesis is needed because `Shell.parse?` involves native string
operations (`String.toLower`, `replace`, `splitOn`) that the Lean kernel
cannot reduce. This is one witness for one query, not full coverage of all
query forms. -/
theorem shellPipeline_coverage_of
    {text : String} {query : Shell.Query}
    (hp : Shell.parse? text = some query)
    (hi : shellInterpreter.interpret (BTree.Query.ReadModel.ofList [])
      ⟨query.key.map Shell.seek |>.getD Shell.scan, query⟩ = .ok
        ⟨query.columns.map Shell.Column.name, []⟩) :
    AcceptedFormCoverage shellParser shellCompiler shellInterpreter () :=
  ⟨_, _, _, shellPipeline_parse_ok_interp_ok _ _ _ _ hp hi⟩

-- ============================================================
-- § 6. Narrow parser refinement
-- ============================================================

/-- The full shell narrow parser is wider than the scan-only parser: when
the full parser returns `none`, the scan-only parser also returns `none`. -/
theorem scanOnlyParser_wider_excludes :
    NarrowParserWider scanOnlyParser shellNarrowParser := by
  intro text h
  simp only [scanOnlyParser, shellNarrowParser] at h ⊢
  rw [h]

end Silmaril.Machine.SQLite.Compiler.Adapter
