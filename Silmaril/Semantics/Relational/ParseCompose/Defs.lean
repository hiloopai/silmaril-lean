module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs
public import Silmaril.Prelude.UB.Defs

/-!
# Parse composition: Stmt = I by composition with parser

Generic framework for composing a parser with an evaluator, where the
statement type is the input itself (typically bytes). The parser provides
structure; the composition classifies parse outcomes (miss, error, UB) into
the relational UB algebra.

Two composition modes are provided:

## Success-only projections (`toExplicit`, `toCatastrophic`)

| Parse result | Explicit model | Catastrophic model |
|---|---|---|
| `.ok a` | `defined (eval a)` | `defined (eval a)` |
| `.miss` | `defined ∅` | `defined ∅` |
| `.error e` | `defined ∅` | `defined ∅` |
| `.ub reason` | `undefined reason` | `⊤` |

These project onto the success path only. Miss and error both map to
`defined ∅`: they are ordinary (not UB), but the error value `e` is
**dropped**. Use when the downstream consumer needs only the result set
and UB classification, not the parse error identity.

## Error-preserving observations (`toExplicitPreserving`, `toCatastrophicPreserving`)

| Parse result | Explicit model | Catastrophic model |
|---|---|---|
| `.ok a` | `defined (Except.ok '' eval a)` | `defined (Except.ok '' eval a)` |
| `.miss` | `defined ∅` | `defined ∅` |
| `.error e` | `defined {.error e}` | `defined {.error e}` |
| `.ub reason` | `undefined reason` | `⊤` |

These wrap the result type in `Except E` and preserve parse errors as
singleton ordinary results. Miss remains an explicit empty choice; UB
remains distinct. No parse observation is lost in this mode.

The framework is generic over the input type `I`, with a type alias
`ByteStmtParser` for `ByteArray` input. A concrete `ByteArray` decoding
bridge with invalid-input policy is a planned follow-up; `ByteStmtParser`
alone does not specify decoding behavior.
-/

@[expose] public section

namespace Silmaril.Relational.ParseCompose

open Silmaril (UB)
open Silmaril.SQLite.Relational.Compiler
  (ParserSig NarrowParserSig NarrowParserRefines NarrowParserWider)
open Silmaril.Relational.UB
  (Explicit Catastrophic ExplicitQuery CatastrophicQuery)

-- ============================================================
-- § 1. Parse outcome
-- ============================================================

/-- A four-way parse outcome, generic over the parsed AST type `A` and the
error type `E`. Distinguishes between:
- `.ok a`: successful parse producing AST `a`
- `.miss`: input does not match this parser's profile (backtrackable)
- `.error e`: definite parse error `e` (not backtrackable)
- `.ub reason`: undefined behavior in the input -/
inductive ParseOutcome (A : Type) (E : Type) where
  | ok (a : A)
  | miss
  | error (e : E)
  | ub (reason : String)
  deriving Repr

namespace ParseOutcome

variable {A B E F : Type}

/-- Is this outcome a successful parse? -/
def isOk : ParseOutcome A E → Bool
  | .ok _ => true
  | _ => false

/-- Is this outcome undefined behavior? -/
def isUB : ParseOutcome A E → Bool
  | .ub _ => true
  | _ => false

/-- Is this outcome an ordinary failure (miss or error, not UB)? -/
def isOrdinaryFailure : ParseOutcome A E → Bool
  | .miss | .error _ => true
  | _ => false

/-- Map over a successful parse result. -/
def map (f : A → B) : ParseOutcome A E → ParseOutcome B E
  | .ok a => .ok (f a)
  | .miss => .miss
  | .error e => .error e
  | .ub reason => .ub reason

/-- Map over the error type. -/
def mapError (f : E → F) : ParseOutcome A E → ParseOutcome A F
  | .ok a => .ok a
  | .miss => .miss
  | .error e => .error (f e)
  | .ub reason => .ub reason

/-- Classify into the `UB` tag: `.ok` for ordinary outcomes (success, miss,
error), `.ub` for undefined behavior. Miss and error are ordinary—they are
not routed into UB. -/
def toUB : ParseOutcome A E → UB (Option A)
  | .ok a => .ok (some a)
  | .miss | .error _ => .ok none
  | .ub _ => .ub

/-- **Success-only projection** into the explicit UB model. On successful
parse, produces `defined (eval a)`; on miss or error, produces `defined ∅`.
The error value `e` is dropped: `.error e` and `.miss` are indistinguishable
in the output. Use `toExplicitPreserving` to retain error identity. -/
def toExplicit {Result Reason : Type*}
    (eval : A → Set Result) (ubReason : String → Reason) :
    ParseOutcome A E → Explicit Result Reason
  | .ok a => Explicit.defined (eval a)
  | .miss | .error _ => Explicit.defined ∅
  | .ub reason => Explicit.undefined (ubReason reason)

/-- **Success-only projection** into the catastrophic UB model. On successful
parse, produces `defined (eval a)`; on miss or error, produces `defined ∅`.
The error value `e` is dropped. Use `toCatastrophicPreserving` to retain
error identity. -/
def toCatastrophic {Result : Type*}
    (eval : A → Set Result) :
    ParseOutcome A E → Catastrophic Result
  | .ok a => Catastrophic.defined (eval a)
  | .miss | .error _ => Catastrophic.defined ∅
  | .ub _ => ⊤

/-- **Error-preserving observation** into the explicit UB model. Wraps the
result type in `Except E` so that parse errors are retained as singleton
ordinary results:
- `.ok a` → `defined (Except.ok '' eval a)` (success results, wrapped)
- `.miss` → `defined ∅` (input outside profile: explicit empty choice)
- `.error e` → `defined {.error e}` (error preserved as singleton result)
- `.ub reason` → `undefined reason` (UB, distinct)

No parse observation is lost. Compare `toExplicit`, which drops error
identity. -/
def toExplicitPreserving {Result Reason : Type*}
    (eval : A → Set Result) (ubReason : String → Reason) :
    ParseOutcome A E → Explicit (Except E Result) Reason
  | .ok a => Explicit.defined (Except.ok '' eval a)
  | .miss => Explicit.defined ∅
  | .error e => Explicit.defined {.error e}
  | .ub reason => Explicit.undefined (ubReason reason)

/-- **Error-preserving observation** into the catastrophic UB model. Wraps the
result type in `Except E` so that parse errors are retained as singleton
ordinary results. See `toExplicitPreserving` for the full table. -/
def toCatastrophicPreserving {Result : Type*}
    (eval : A → Set Result) :
    ParseOutcome A E → Catastrophic (Except E Result)
  | .ok a => Catastrophic.defined (Except.ok '' eval a)
  | .miss => Catastrophic.defined ∅
  | .error e => Catastrophic.defined {.error e}
  | .ub _ => ⊤

/-- Widen a parse outcome: promote miss to UB. This turns "input outside
profile" into "undefined behavior", matching the `NarrowParserSig`
convention where `none` means unspecified. Error outcomes remain errors. -/
def widenMiss : ParseOutcome A E → ParseOutcome A E
  | .miss => .ub "unspecified (widened from miss)"
  | other => other

/-- Widen a parse outcome: promote both miss and error to UB. Use when
the composition treats all non-ok outcomes as undefined. -/
def widenAll : ParseOutcome A E → ParseOutcome A E
  | .miss => .ub "unspecified (widened from miss)"
  | .error _ => .ub "undefined (widened from error)"
  | other => other

end ParseOutcome

-- ============================================================
-- § 2. Statement parser
-- ============================================================

/-- A statement parser maps input of type `I` to a four-way parse outcome.
The name reflects that "statements are input" (Stmt = I): the parser
provides structure, the input is the statement. -/
structure StmtParser (I A E : Type) where
  parse : I → ParseOutcome A E

/-- Byte-level statement parser: input is `ByteArray`. This is a type alias
only; it does not specify a decoding bridge or invalid-input policy. A
concrete `ByteArray` decoder with verified behavior is a planned follow-up. -/
abbrev ByteStmtParser (A E : Type) := StmtParser ByteArray A E

-- ============================================================
-- § 3. Lifting from existing parser types
-- ============================================================

/-- Lift a `ParserSig` (Except-based, no UB distinction) to a `StmtParser`.
All `Except.error` values become ordinary parse errors. There is no UB case:
`ParserSig` does not model undefined behavior. -/
def StmtParser.ofParserSig {I A E : Type} (parser : ParserSig I A E) : StmtParser I A E where
  parse input := match parser.parse input with
    | .ok a => .ok a
    | .error e => .error e

/-- Lift a `NarrowParserSig` (Option-based, `none` = unspecified) to a
`StmtParser`. `none` is classified as UB (the parser's profile does not
cover the input), following the narrow parser's convention. The error type
is `PEmpty` since `NarrowParserSig` has no error channel. -/
def StmtParser.ofNarrow {I A : Type} (narrow : NarrowParserSig I A) : StmtParser I A PEmpty where
  parse input := match narrow.parse? input with
    | some a => .ok a
    | none => .ub "unspecified"

/-- Lift a `NarrowParserSig` with an explicit miss/UB distinction provided
by a predicate: inputs that the predicate accepts and the parser rejects
are UB; inputs that the predicate rejects are ordinary misses. -/
def StmtParser.ofNarrowWithDomain {I A : Type}
    (narrow : NarrowParserSig I A) (inDomain : I → Bool) :
    StmtParser I A PEmpty where
  parse input := match narrow.parse? input with
    | some a => .ok a
    | none => if inDomain input then .ub "in domain but unrecognized"
              else .miss

-- ============================================================
-- § 4. Composition into UB algebra
-- ============================================================

/-- **Success-only projection.** Compose a parser with a result-set evaluator,
producing an explicit query. The error value is dropped on parse failure
(see `toExplicit`). Use `toExplicitQueryPreserving` to retain error identity.
The DB parameter enters only the evaluator; the parser is stateless. -/
def StmtParser.toExplicitQuery
    {I A E : Type} {DB Result Reason : Type*}
    (parser : StmtParser I A E)
    (eval : DB → A → Set Result)
    (ubReason : String → Reason) :
    ExplicitQuery DB I Result Reason :=
  fun db input => (parser.parse input).toExplicit (eval db) ubReason

/-- **Success-only projection.** Compose a parser with a result-set evaluator,
producing a catastrophic query. The error value is dropped on parse failure
(see `toCatastrophic`). Use `toCatastrophicQueryPreserving` to retain error
identity. -/
def StmtParser.toCatastrophicQuery
    {I A E : Type} {DB Result : Type*}
    (parser : StmtParser I A E)
    (eval : DB → A → Set Result) :
    CatastrophicQuery DB I Result :=
  fun db input => (parser.parse input).toCatastrophic (eval db)

/-- **Error-preserving observation.** Compose a parser with a result-set
evaluator, producing an explicit query over `Except E Result`. Parse errors
are retained as singleton ordinary results. See `toExplicitPreserving`. -/
def StmtParser.toExplicitQueryPreserving
    {I A E : Type} {DB Result Reason : Type*}
    (parser : StmtParser I A E)
    (eval : DB → A → Set Result)
    (ubReason : String → Reason) :
    ExplicitQuery DB I (Except E Result) Reason :=
  fun db input => (parser.parse input).toExplicitPreserving (eval db) ubReason

/-- **Error-preserving observation.** Compose a parser with a result-set
evaluator, producing a catastrophic query over `Except E Result`. Parse
errors are retained as singleton ordinary results.
See `toCatastrophicPreserving`. -/
def StmtParser.toCatastrophicQueryPreserving
    {I A E : Type} {DB Result : Type*}
    (parser : StmtParser I A E)
    (eval : DB → A → Set Result) :
    CatastrophicQuery DB I (Except E Result) :=
  fun db input => (parser.parse input).toCatastrophicPreserving (eval db)

-- ============================================================
-- § 5. Read and write shape predicates
-- ============================================================

/-- A parse composition has deterministic read shape when the evaluator
produces at most one result per AST. The parser itself is always
deterministic (it is a pure function). -/
def DeterministicEval {DB A Result : Type*} (eval : DB → A → Set Result) : Prop :=
  ∀ db a, (eval db a).Subsingleton

/-- A parse composition produces a nondeterministic result set when the
evaluator may produce multiple results for some input. -/
def NondeterministicEval {DB A Result : Type*} (eval : DB → A → Set Result) : Prop :=
  ∃ db a r₁ r₂, r₁ ≠ r₂ ∧ r₁ ∈ eval db a ∧ r₂ ∈ eval db a

/-- A stateful evaluator produces results together with a final database
state. The result set may contain multiple `(result, finalDB)` pairs. -/
abbrev StatefulEval (DB A Result : Type*) := DB → A → Set (Result × DB)

/-- A stateful evaluator has deterministic write shape when both the result
and the final state are determined by the input. -/
def DeterministicWrite {DB A Result : Type*}
    (eval : StatefulEval DB A Result) : Prop :=
  ∀ db a, (eval db a).Subsingleton

/-- A stateful evaluator has nondeterministic write shape when it may
produce different final states for the same input. -/
def NondeterministicWrite {DB A Result : Type*}
    (eval : StatefulEval DB A Result) : Prop :=
  ∃ db a p₁ p₂, p₁ ≠ p₂ ∧ p₁ ∈ eval db a ∧ p₂ ∈ eval db a

-- ============================================================
-- § 6. Pre-state preservation
-- ============================================================

/-- Pre-state preservation for a stateful composition: when the parser fails
(miss, error, or UB), the evaluator is not invoked and the state does not
change. This is a correctness condition on the composition pattern, not on
the parser or evaluator individually. -/
def StatefulPreservation {I A E : Type} {DB Result : Type*}
    (parser : StmtParser I A E)
    (run : I → DB → Set (Result × DB)) : Prop :=
  ∀ input db, (parser.parse input).isOk = false →
    ∀ r db', (r, db') ∈ run input db → db' = db

/-- **Success-only.** The canonical stateful composition: on success, evaluate;
on failure, produce no results. No side effects occur before successful parse.
Error identity is not preserved. Use `composeStatefulPreserving` to retain it. -/
def StmtParser.composeStateful
    {I A E : Type} {DB Result : Type*}
    (parser : StmtParser I A E)
    (eval : StatefulEval DB A Result) :
    I → DB → Set (Result × DB) :=
  fun input db =>
    match parser.parse input with
    | .ok a => eval db a
    | .miss | .error _ | .ub _ => ∅

/-- **Error-preserving.** The canonical stateful composition that retains parse
errors as observable results: on success, evaluate and wrap each result in
`Except.ok`; on parse error, observe the error as a singleton with the
pre-state unchanged; on miss or UB, produce no results. -/
def StmtParser.composeStatefulPreserving
    {I A E : Type} {DB Result : Type*}
    (parser : StmtParser I A E)
    (eval : StatefulEval DB A Result) :
    I → DB → Set (Except E Result × DB) :=
  fun input db =>
    match parser.parse input with
    | .ok a => (fun p => (Except.ok p.1, p.2)) '' eval db a
    | .error e => {(Except.error e, db)}
    | .miss | .ub _ => ∅

-- ============================================================
-- § 7. Shared-defined agreement
-- ============================================================

/-- Two statement parsers agree on the defined domain when they produce
the same AST for every input where both succeed. -/
def SharedDefined {I A E₁ E₂ : Type}
    (p₁ : StmtParser I A E₁) (p₂ : StmtParser I A E₂) : Prop :=
  ∀ input a₁ a₂,
    p₁.parse input = .ok a₁ → p₂.parse input = .ok a₂ → a₁ = a₂

end Silmaril.Relational.ParseCompose
