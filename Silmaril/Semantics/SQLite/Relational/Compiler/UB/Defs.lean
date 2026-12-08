module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Defs

/-!
# Catastrophic and explicit UB for the SQL pipeline

Narrow parsers (`NarrowParserSig`) return `none` on inputs outside their
profile. Here we interpret that `none` as abstract UB and compose with the
pure AST pipeline to produce `Catastrophic` and `Explicit` query semantics
over the `Silmaril.Relational.UB` carriers.

**Order orientation.** In both `Catastrophic` and `Explicit`, implementations
sit on the left of `≤`. A wider parser (fewer `none` inputs) produces a
tighter (lower) pipeline outcome, because `Catastrophic.defined {result} ≤ ⊤`.
Ordinary errors (from the compiler or interpreter) live in the `Result` type
and are part of the defined outcome, not UB.

**Stateful pipelines.** `narrowStatefulCatastrophic` pairs the pure result
with a post-state, giving `Catastrophic (Result × σ)`. The state is
explicit in the outcome, so refinement constrains both result and state.
This shows the `StateT` lift: a pure pipeline's UB classification is
preserved when the state passes through unchanged.

**Composition via bind.** The catastrophic pipeline is defined as
`Catastrophic.bind (parseCatastrophic narrow text) (astContinuation ...)`.
Monotonicity follows from `Catastrophic.bind_mono` in the existing API.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler.UB

open Silmaril.Relational.UB (Catastrophic Explicit CatastrophicQuery)
open Silmaril.SQLite.Relational.Compiler (NarrowParserSig CompilerSig InterpreterSig
  pipelineFromAST NarrowParserRefines NarrowParserWider)

variable {Text AST Catalog Code DB Result CompileError InterpError : Type}

-- ============================================================
-- § 1. Narrow parser → Catastrophic parse outcome
-- ============================================================

/-- Lift a narrow parser to a catastrophic outcome per text input.
`none` becomes `⊤` (catastrophic UB); `some ast` becomes a defined
singleton `Catastrophic.pure ast`. This is the first stage of the
catastrophic pipeline decomposition via `Catastrophic.bind`. -/
def parseCatastrophic
    (narrow : NarrowParserSig Text AST) (text : Text) : Catastrophic AST :=
  match narrow.parse? text with
  | some ast => Catastrophic.pure ast
  | none => ⊤

/-- Lift a narrow parser to an explicit UB outcome. `none` becomes an
undefined reason (tagged with the input text); `some ast` becomes a
defined singleton with empty reason set. -/
def parseExplicit
    (narrow : NarrowParserSig Text AST) (text : Text) :
    Explicit AST (PLift Text) :=
  match narrow.parse? text with
  | some ast => Explicit.defined {ast}
  | none => Explicit.undefined ⟨text⟩

-- ============================================================
-- § 2. AST continuation
-- ============================================================

/-- The AST-level continuation: a pure compiler+interpreter produces a
defined singleton outcome per AST. Ordinary compile/interpret errors
are part of the defined result type, not UB. This is the second stage
of the catastrophic pipeline decomposition. -/
def astContinuation
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (ast : AST) :
    Catastrophic (Except (CompileError ⊕ InterpError) Result) :=
  Catastrophic.pure (pipelineFromAST compiler interpreter catalog db ast)

-- ============================================================
-- § 3. Full catastrophic pipeline
-- ============================================================

/-- The catastrophic pipeline outcome at a text input: bind the parsed
catastrophic outcome with the AST continuation. At parsed inputs, this
equals the defined singleton from the AST pipeline. At unparsed inputs
(UB), this is `⊤`.

Monotonicity in the parser follows from `Catastrophic.bind_mono`:
a wider parser gives a tighter (lower) first stage, and the shared
AST continuation is unchanged. -/
noncomputable def narrowPipelineCatastrophic
    (narrow : NarrowParserSig Text AST)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (text : Text) :
    Catastrophic (Except (CompileError ⊕ InterpError) Result) :=
  Catastrophic.bind (parseCatastrophic narrow text)
    (astContinuation compiler interpreter catalog db)

/-- The catastrophic pipeline as a `CatastrophicQuery`. -/
noncomputable def narrowPipelineCatastrophicQuery
    (narrow : NarrowParserSig Text AST)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) :
    CatastrophicQuery DB Text (Except (CompileError ⊕ InterpError) Result) :=
  fun db text => narrowPipelineCatastrophic narrow compiler interpreter catalog db text

-- ============================================================
-- § 4. Full explicit pipeline
-- ============================================================

/-- The explicit UB pipeline: defined results with reason set.
At parsed inputs, the result is a defined singleton with empty reasons.
At unparsed inputs, the result is `Explicit.undefined` with the
input text as the UB reason. -/
def narrowPipelineExplicit
    (narrow : NarrowParserSig Text AST)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (text : Text) :
    Explicit (Except (CompileError ⊕ InterpError) Result) (PLift Text) :=
  match narrow.parse? text with
  | some ast => Explicit.defined
      {pipelineFromAST compiler interpreter catalog db ast}
  | none => Explicit.undefined ⟨text⟩

-- ============================================================
-- § 5. Stateful catastrophic pipeline (StateT lift)
-- ============================================================

/-- The catastrophic pipeline with observable state: result paired with
post-state. For a pure pipeline, the state passes through unchanged.
Refinement in `Catastrophic (Result × σ)` constrains both the result
and the post-state.

This demonstrates the `StateT` lift: the pure pipeline's catastrophic
classification is preserved when the state is threaded unchanged.
A stateful interpreter (e.g. one issuing store operations) would
update the state; the same `Catastrophic` carrier models both. -/
def narrowStatefulCatastrophic
    {σ : Type}
    (narrow : NarrowParserSig Text AST)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (state : σ) (text : Text) :
    Catastrophic (Except (CompileError ⊕ InterpError) Result × σ) :=
  match narrow.parse? text with
  | some ast => Catastrophic.defined
      {(pipelineFromAST compiler interpreter catalog db ast, state)}
  | none => ⊤

end Silmaril.SQLite.Relational.Compiler.UB
