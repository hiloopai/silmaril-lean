module

public import Silmaril.Semantics.SQLite.Relational.Fragment.Defs

/-!
# Compiler contracts: parametric pipeline and behavior refinement

A single-threaded fixed-name VFS skeleton parametric in three components:
a SQL parser, a fallible AST→VDBE compiler, and a VDBE interpreter.
Each component may be independently effectful/stateful or pure/stateless.

The pipeline composes monotonic pieces under behavior inclusion and monotone
bind. The abstract variant uses the relational `Explicit` and `Catastrophic`
UB types from `Silmaril.Relational.UB`: omitted modeled-profile inputs carry
a separate terminal UB effect, with fewer UB behaviors refining more. Concrete
errors (parse failure, compile failure, VM fault) are ordinary results.

Compilation soundness is stated against an independent relational evaluation
(`QueryRel`). Accepted-form coverage is a separate, non-vacuous witness.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler

open Silmaril.Relational (QueryRel)
open Silmaril.Relational.UB (Explicit Catastrophic ExplicitQuery CatastrophicQuery)

universe u

-- ============================================================
-- § 1. Component signatures
-- ============================================================

/-- A parser maps text to either a parse error or a typed AST fragment. -/
structure ParserSig (Text AST ParseError : Type) where
  parse : Text → Except ParseError AST

/-- A fallible compiler maps AST (in some catalog context) to either
a compile error or a typed VDBE program descriptor. -/
structure CompilerSig (AST Catalog Code CompileError : Type) where
  compile : Catalog → AST → Except CompileError Code

/-- An interpreter executes compiled code against a database snapshot
and returns a typed result. It may also fault. -/
structure InterpreterSig (Code DB Result InterpError : Type) where
  interpret : DB → Code → Except InterpError Result

-- ============================================================
-- § 2. Pipeline composition
-- ============================================================

/-- All errors in the pipeline are ordinary results (Except), not UB. -/
inductive PipelineError (ParseError CompileError InterpError : Type) where
  | parse (error : ParseError)
  | compile (error : CompileError)
  | interpret (error : InterpError)
  deriving DecidableEq, Repr

/-- The composed pipeline: parse, then compile, then interpret. -/
def pipeline
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (text : Text) :
    Except (PipelineError ParseError CompileError InterpError) Result :=
  match parser.parse text with
  | .error e => .error (.parse e)
  | .ok ast =>
    match compiler.compile catalog ast with
    | .error e => .error (.compile e)
    | .ok code =>
      match interpreter.interpret db code with
      | .error e => .error (.interpret e)
      | .ok result => .ok result

-- ============================================================
-- § 3. Relational denotation of a pipeline
-- ============================================================

/-- The pipeline denotation as a `QueryRel`. The database is the initial state,
the query is the SQL text, and the result is the pipeline output. -/
def pipelineRel
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) :
    QueryRel DB Text (Except (PipelineError ParseError CompileError InterpError) Result) :=
  QueryRel.ofTotal (pipeline parser compiler interpreter catalog)

-- ============================================================
-- § 4. Behavior refinement for components
-- ============================================================

/-- A parser refines another if at every text input, every result of the
implementation is also a result of the specification. For total pure
parsers this reduces to extensional equality. -/
def ParserRefines
    {Text AST ParseError : Type}
    (impl spec : ParserSig Text AST ParseError) : Prop :=
  ∀ text, impl.parse text = spec.parse text

/-- A compiler refines another at a fixed catalog. -/
def CompilerRefines
    {AST Catalog Code CompileError : Type}
    (catalog : Catalog)
    (impl spec : CompilerSig AST Catalog Code CompileError) : Prop :=
  ∀ ast, impl.compile catalog ast = spec.compile catalog ast

/-- An interpreter refines another at a fixed database. -/
def InterpreterRefines
    {Code DB Result InterpError : Type}
    (db : DB)
    (impl spec : InterpreterSig Code DB Result InterpError) : Prop :=
  ∀ code, impl.interpret db code = spec.interpret db code

-- ============================================================
-- § 5. Pointwise behavior refinement of pipelines
-- ============================================================

/-- A pipeline refines another pointwise when each component refines. -/
def PipelineRefines
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (catalog : Catalog) (db : DB)
    (implP specP : ParserSig Text AST ParseError)
    (implC specC : CompilerSig AST Catalog Code CompileError)
    (implI specI : InterpreterSig Code DB Result InterpError) : Prop :=
  ParserRefines implP specP ∧
  CompilerRefines catalog implC specC ∧
  InterpreterRefines db implI specI

-- ============================================================
-- § 6. Compilation soundness
-- ============================================================

/-- Successful compilation soundness: when the pipeline produces a result
(no error), it agrees with an independent relational evaluation. -/
def CompilationSound
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog)
    (spec : QueryRel DB Text Result) : Prop :=
  ∀ db text result,
    pipeline parser compiler interpreter catalog db text = .ok result →
    spec db text result

/-- Accepted-form coverage: the compilation pipeline accepts at least one
input, witnessed by a concrete database, text, and successful result. -/
def AcceptedFormCoverage
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) : Prop :=
  ∃ db text result,
    pipeline parser compiler interpreter catalog db text = .ok (result : Result)

-- ============================================================
-- § 7. Abstract UB variant
-- ============================================================

/-- A narrower parser that returns `none` on inputs outside its profile.
The abstract variant interprets `none` as "unspecified" (UB), not as a
parse error. Fewer unspecified inputs refine more. -/
structure NarrowParserSig (Text AST : Type) where
  parse? : Text → Option AST

/-- Extend a narrow parser with explicit UB for unrecognized inputs. -/
noncomputable def NarrowParserSig.toExplicit
    {Text AST CompileError InterpError Result : Type}
    (narrow : NarrowParserSig Text AST)
    (rest : AST → Except (PipelineError PEmpty CompileError InterpError) Result) :
    ExplicitQuery Unit Text (Except (PipelineError PEmpty CompileError InterpError) Result)
      (PLift Text) :=
  fun () text =>
    match narrow.parse? text with
    | some ast => Explicit.defined {rest ast}
    | none => Explicit.undefined ⟨text⟩

/-- A narrower parser refines a wider one when it agrees on the defined
overlap and returns `none` only where the wider parser also returns `none`
or returns a matching AST. In abstract interpretation: the narrower parser
is less defined. -/
def NarrowParserRefines
    {Text AST : Type}
    (narrower wider : NarrowParserSig Text AST) : Prop :=
  ∀ text, narrower.parse? text = none ∨ narrower.parse? text = wider.parse? text

/-- A wider parser refines the narrower one (fewer UB behaviors). -/
def NarrowParserWider
    {Text AST : Type}
    (narrower wider : NarrowParserSig Text AST) : Prop :=
  ∀ text, wider.parse? text = none → narrower.parse? text = none

end Silmaril.SQLite.Relational.Compiler
