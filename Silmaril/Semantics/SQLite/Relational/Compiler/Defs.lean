module

public import Silmaril.Semantics.SQLite.Relational.Fragment.Defs

/-!
# Compiler contracts: pure parametric pipeline with separate AST and text entry points

Pure total contracts for the SQL compilation pipeline, parametric in three
separately replaceable components: a SQL parser (`ParserSig`), a fallible
AST→code compiler (`CompilerSig`), and a code interpreter (`InterpreterSig`).
All three are pure functions returning `Except`.

The AST-level pipeline (`pipelineFromAST`) composes compile→interpret and is
the primitive. The text-level pipeline (`pipeline`) parses first, then
delegates to `pipelineFromAST`. Component refinement is extensional equality
(pointwise agreement), and pipeline monotonicity follows by sequential
composition—not a blanket lattice on all sound compilers.

The `NarrowParserSig` variant models the error-vs-UB distinction for query
parsing: `none` means unspecified (outside the parser's profile), not a parse
error. `NarrowParserRefines` and `NarrowParserWider` express the refinement
preorder on this abstract-interpretation surface.

Compilation soundness is stated against an independent relational evaluation
(`QueryRel`). Accepted-form coverage is a separate existential witness (one
conditional witness, not full coverage of all query forms).

The session task will build effect-polymorphic composition and lift these pure
adapters into the VM/storage/session lifecycle.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler

open Silmaril.Relational (QueryRel)
open Silmaril.Relational.UB (Explicit Catastrophic ExplicitQuery CatastrophicQuery)

-- ============================================================
-- § 1. Component signatures
-- ============================================================

/-- A pure parser maps text to either a parse error or a typed AST fragment. -/
structure ParserSig (Text AST ParseError : Type) where
  parse : Text → Except ParseError AST

/-- A pure fallible compiler maps AST (in some catalog context) to either
a compile error or a typed code descriptor. -/
structure CompilerSig (AST Catalog Code CompileError : Type) where
  compile : Catalog → AST → Except CompileError Code

/-- A pure interpreter executes compiled code against a database snapshot
and returns a typed result or an interpretation error. -/
structure InterpreterSig (Code DB Result InterpError : Type) where
  interpret : DB → Code → Except InterpError Result

-- ============================================================
-- § 2. Pipeline composition
-- ============================================================

/-- All errors in the pipeline are ordinary `Except` results, not UB. -/
inductive PipelineError (ParseError CompileError InterpError : Type) where
  | parse (error : ParseError)
  | compile (error : CompileError)
  | interpret (error : InterpError)
  deriving DecidableEq, Repr

/-- The AST-level pipeline: compile then interpret. This is the primitive
composition; callers with a pre-parsed AST enter here directly. The
text-level `pipeline` delegates to this after parsing. -/
def pipelineFromAST
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (ast : AST) :
    Except (CompileError ⊕ InterpError) Result :=
  match compiler.compile catalog ast with
  | .error e => .error (.inl e)
  | .ok code =>
    match interpreter.interpret db code with
    | .error e => .error (.inr e)
    | .ok result => .ok result

/-- The text-level pipeline: parse, then delegate to `pipelineFromAST`,
lifting compile/interpret errors into `PipelineError`. -/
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
    match pipelineFromAST compiler interpreter catalog db ast with
    | .ok result => .ok result
    | .error (.inl e) => .error (.compile e)
    | .error (.inr e) => .error (.interpret e)

-- ============================================================
-- § 3. Relational denotation
-- ============================================================

/-- The AST-level pipeline as a `QueryRel`: database × AST → result. -/
def pipelineFromASTRel
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) :
    QueryRel DB AST (Except (CompileError ⊕ InterpError) Result) :=
  QueryRel.ofTotal (pipelineFromAST compiler interpreter catalog)

/-- The text-level pipeline as a `QueryRel`: database × text → result. -/
def pipelineRel
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) :
    QueryRel DB Text (Except (PipelineError ParseError CompileError InterpError) Result) :=
  QueryRel.ofTotal (pipeline parser compiler interpreter catalog)

-- ============================================================
-- § 4. Component refinement (extensional equality)
-- ============================================================

/-- Extensional equality of two parsers: at every input, they return the
same result. -/
def ParserRefines
    {Text AST ParseError : Type}
    (impl spec : ParserSig Text AST ParseError) : Prop :=
  ∀ text, impl.parse text = spec.parse text

/-- Extensional equality of two compilers at a fixed catalog. -/
def CompilerRefines
    {AST Catalog Code CompileError : Type}
    (catalog : Catalog)
    (impl spec : CompilerSig AST Catalog Code CompileError) : Prop :=
  ∀ ast, impl.compile catalog ast = spec.compile catalog ast

/-- Extensional equality of two interpreters at a fixed database. -/
def InterpreterRefines
    {Code DB Result InterpError : Type}
    (db : DB)
    (impl spec : InterpreterSig Code DB Result InterpError) : Prop :=
  ∀ code, impl.interpret db code = spec.interpret db code

-- ============================================================
-- § 5. Pipeline refinement (conjunction of component equalities)
-- ============================================================

/-- The AST-level pipeline agrees when compiler and interpreter agree. -/
def PipelineFromASTRefines
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (catalog : Catalog) (db : DB)
    (implC specC : CompilerSig AST Catalog Code CompileError)
    (implI specI : InterpreterSig Code DB Result InterpError) : Prop :=
  CompilerRefines catalog implC specC ∧
  InterpreterRefines db implI specI

/-- The text-level pipeline agrees when all three components agree. -/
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

/-- Soundness of the AST-level pipeline: when compile→interpret produces a
result (no error), it agrees with an independent relational evaluation over
ASTs. -/
def CompilationSoundAST
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog)
    (spec : QueryRel DB AST Result) : Prop :=
  ∀ db ast result,
    pipelineFromAST compiler interpreter catalog db ast = .ok result →
    spec db ast result

/-- Soundness of the text-level pipeline: when the full pipeline produces a
result (no error), it agrees with an independent relational evaluation. -/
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

/-- Accepted-form coverage of the AST-level pipeline: compile→interpret
accepts at least one input, witnessed by a concrete database, AST, and
successful result. This is one existential witness, not full coverage
of all query forms. -/
def AcceptedFormCoverageAST
    {AST Catalog Code DB Result CompileError InterpError : Type}
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) : Prop :=
  ∃ db ast result,
    pipelineFromAST compiler interpreter catalog db ast = .ok (result : Result)

/-- Accepted-form coverage of the text-level pipeline: the pipeline accepts
at least one input, witnessed by a concrete database, text, and successful
result. This is one existential witness, not full coverage of all query
forms. -/
def AcceptedFormCoverage
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    (parser : ParserSig Text AST ParseError)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) : Prop :=
  ∃ db text result,
    pipeline parser compiler interpreter catalog db text = .ok (result : Result)

-- ============================================================
-- § 7. Narrow parser: error vs abstract UB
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
or returns a matching AST. -/
def NarrowParserRefines
    {Text AST : Type}
    (narrower wider : NarrowParserSig Text AST) : Prop :=
  ∀ text, narrower.parse? text = none ∨ narrower.parse? text = wider.parse? text

/-- A wider parser covers the narrower one: if the wider parser returns
`none` (unspecified), the narrower one must also. -/
def NarrowParserWider
    {Text AST : Type}
    (narrower wider : NarrowParserSig Text AST) : Prop :=
  ∀ text, wider.parse? text = none → narrower.parse? text = none

end Silmaril.SQLite.Relational.Compiler
