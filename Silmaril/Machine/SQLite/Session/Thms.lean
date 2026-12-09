module

public import Silmaril.Machine.SQLite.Session.Defs
public import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-! # Session skeleton theorems: pure agreement and pipeline congruence

Proved (standard axioms):

**AST-level (compile→interpret):**

* `astPipeline_id_eq_pipelineFromAST`: the monadic AST pipeline in `Id` with
  lifted pure components agrees with `pipelineFromAST` (#9697).
* `astPipeline_congr`: compiler + interpreter pointwise equality implies
  `astPipeline` agreement in any monad.

**Text-level (parse→compile→interpret):**

* `mpipeline_id_eq_pipeline`: the monadic text pipeline in `Id` with lifted pure
  components yields the same result as the pure `pipeline`.
* `shellSession_eq_pipeline`: the concrete Shell session gives the same result
  as the pure Shell pipeline.
* `mpipeline_congr`: component-wise pointwise equality implies pipeline
  agreement, in any monad. Uses `astPipeline_congr` for the AST tail.

**Lifting preserves refinement:**

* `liftParser_refines`, `liftCompiler_refines`, `liftInterpreter_refines`.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session

open Silmaril.SQLite.Relational.Compiler
open Silmaril.Machine.SQLite.Compiler.Adapter
open Silmaril.Formats.Sqlite

-- ============================================================
-- § 1. AST-level pure agreement
-- ============================================================

/-- The monadic AST pipeline in `Id` with lifted pure components agrees with
the pure `pipelineFromAST` (#9697). The proof is definitional: `>>=` and
`pure` in `Id` are function application and identity.

This connects the effectful `astPipeline` to the pure reference without
duplicating its contracts. -/
theorem astPipeline_id_eq_pipelineFromAST
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (ast : AST) :
    astPipeline (m := Id) (liftCompiler compiler) (liftInterpreter interpreter db)
      catalog ast =
    pipelineFromAST compiler interpreter catalog db ast := by
  unfold astPipeline pipelineFromAST liftCompiler liftInterpreter
  rfl

-- ============================================================
-- § 2. Text-level pure agreement
-- ============================================================

/-- Running the monadic text pipeline in `Id` with lifted pure components
yields the same result as the pure `pipeline`. The pure `pipeline` delegates
to `pipelineFromAST`; the monadic `mpipeline` delegates to `astPipeline`.
Both are definitionally equal after unfolding. -/
theorem mpipeline_id_eq_pipeline
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (text : Text) :
    mpipeline (m := Id) (liftParser parser) (liftCompiler compiler)
      (liftInterpreter interpreter db) catalog text =
    pipeline parser compiler interpreter catalog db text := by
  unfold mpipeline pipeline astPipeline pipelineFromAST liftParser liftCompiler liftInterpreter
  rfl

/-- The concrete Shell session gives the same result as the pure Shell pipeline.
Direct corollary of `mpipeline_id_eq_pipeline`. -/
theorem shellSession_eq_pipeline (table : Vdbe.Table) (text : String) :
    (shellSession table).executeText text =
    pipeline shellParser shellCompiler shellInterpreter () table text :=
  mpipeline_id_eq_pipeline shellParser shellCompiler shellInterpreter () table text

-- ============================================================
-- § 3. AST-level pipeline congruence
-- ============================================================

/-- Compiler + interpreter pointwise equality implies `astPipeline` agreement
in any monad. This is the monadic generalization of
`pipelineFromAST_monotone` (#9697); the name says "congruence" because the
relation is pointwise equality of component outputs, not a lattice order. -/
theorem astPipeline_congr {m : Type → Type} [Monad m]
    {AST Catalog Code Result CompileError InterpError : Type}
    {catalog : Catalog}
    {implC specC : MCompilerSig m AST Catalog Code CompileError}
    {implI specI : MInterpreterSig m Code Result InterpError}
    (hC : MCompilerRefines catalog implC specC)
    (hI : MInterpreterRefines implI specI) :
    ∀ ast,
      astPipeline implC implI catalog ast =
      astPipeline specC specI catalog ast := by
  intro ast
  have hc : implC.compile catalog ast = specC.compile catalog ast := hC ast
  have hi : ∀ c, implI.interpret c = specI.interpret c := hI
  simp only [astPipeline, hc, hi]

-- ============================================================
-- § 4. Text-level pipeline congruence
-- ============================================================

/-- Component-wise pointwise equality implies text-level pipeline agreement,
in any monad. Uses `astPipeline_congr` for the AST tail, mirroring how
the pure `pipeline_monotone` uses `pipelineFromAST_monotone`. -/
theorem mpipeline_congr {m : Type → Type} [Monad m]
    {Text AST Catalog Code Result ParseError CompileError InterpError : Type}
    {catalog : Catalog}
    {implP specP : MParserSig m Text AST ParseError}
    {implC specC : MCompilerSig m AST Catalog Code CompileError}
    {implI specI : MInterpreterSig m Code Result InterpError}
    (hP : MParserRefines implP specP)
    (hC : MCompilerRefines catalog implC specC)
    (hI : MInterpreterRefines implI specI) :
    ∀ text,
      mpipeline implP implC implI catalog text =
      mpipeline specP specC specI catalog text := by
  intro text
  have hp : implP.parse text = specP.parse text := hP text
  have hAST : ∀ a, astPipeline implC implI catalog a =
    astPipeline specC specI catalog a := astPipeline_congr hC hI
  simp only [mpipeline, hp, hAST]

-- ============================================================
-- § 5. Lifting preserves refinement
-- ============================================================

/-- Lifting preserves pure parser refinement. -/
theorem liftParser_refines {m : Type → Type} [Pure m]
    {Text AST ParseError : Type}
    {impl spec : ParserSig Text AST ParseError}
    (h : ParserRefines impl spec) :
    MParserRefines (m := m) (liftParser impl) (liftParser spec) :=
  fun text => congrArg pure (h text)

/-- Lifting preserves pure compiler refinement. -/
theorem liftCompiler_refines {m : Type → Type} [Pure m]
    {AST Catalog Code CompileError : Type}
    {catalog : Catalog}
    {impl spec : CompilerSig AST Catalog Code CompileError}
    (h : CompilerRefines catalog impl spec) :
    MCompilerRefines (m := m) catalog (liftCompiler impl) (liftCompiler spec) :=
  fun ast => congrArg pure (h ast)

/-- Lifting preserves pure interpreter refinement. -/
theorem liftInterpreter_refines {m : Type → Type} [Pure m]
    {Code DB Result InterpError : Type}
    {db : DB}
    {impl spec : InterpreterSig Code DB Result InterpError}
    (h : InterpreterRefines db impl spec) :
    MInterpreterRefines (m := m) (liftInterpreter impl db) (liftInterpreter spec db) :=
  fun code => congrArg pure (h code)

end Silmaril.Machine.SQLite.Session
