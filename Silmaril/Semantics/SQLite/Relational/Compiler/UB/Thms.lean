module

public import Silmaril.Semantics.SQLite.Relational.Compiler.UB.Defs
public import Silmaril.Semantics.Relational.UB.Bind.Thms
public import Silmaril.Semantics.SQLite.Relational.Compiler.Thms

/-!
# Ordered UB semantics for the SQL pipeline: monotonicity, bind, and state

All theorems are over the catastrophic carrier from `Silmaril.Relational.UB`,
reusing the bind laws and lattice structure proved there. No new lattice is
introduced. All theorems use only the standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Order orientation (Catastrophic).** `impl ≤ spec`: implementations (tighter,
less UB) sit on the left. A wider parser gives a lower (tighter) catastrophic
pipeline outcome. `Explicit` has product-order structure (`results ⊆ ×
reasons ⊆`) where monotonicity takes a different form; this module's
theorems are stated for `Catastrophic` only.

**Monotonicity of parse and pipeline** (§ 1–3):

* `parseCatastrophic_mono`: `NarrowParserRefines narrower wider` implies
  `parseCatastrophic wider text ≤ parseCatastrophic narrower text`.
* `narrowPipelineCatastrophic_mono`: same for the full pipeline.
* `narrowPipelineCatastrophicQuery_mono`: lifted to `CatastrophicQuery`.

**Defined domain agreement** (§ 4):

* `narrowPipelineCatastrophic_agree_on_defined`: on the shared defined
  domain (where both parsers return the same AST), the pipeline outcomes
  are equal, including ordinary errors from compile/interpret.

**Error–UB separation** (§ 5):

* `astContinuation_ne_top`: ordinary pipeline errors are defined, not UB.
* `narrowPipelineCatastrophic_ne_top_of_some`: at a parsed input the
  outcome is defined (never UB), even when the pipeline errors.

**Bind and composition monotonicity** (§ 6):

* `catastrophic_pipeline_bind_mono`: composing two catastrophic stages
  preserves refinement in both stages (direct from `Catastrophic.bind_mono`).

**Component substitution** (§ 7):

* `narrowPipelineCatastrophic_component_eq`: extensionally equal compiler
  and interpreter produce the same catastrophic pipeline.

**Pass-through state** (§ 8):

* `narrowStatefulCatastrophic_mono`: the state-paired pipeline is monotone.
* `narrowStatefulCatastrophic_proj`: projecting away the unchanged state
  agrees with the pure pipeline on parsed inputs. (Pass-through pairing,
  not mutable `StateT`.)

**NarrowParserRefines implies Wider** (§ 9):

* `NarrowParserRefines.toWider`: the stronger condition implies the weaker.

All theorems use only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler.UB

open Silmaril.Relational.UB (Catastrophic Catastrophic.bind_mono Catastrophic.pure_bind
  CatastrophicQuery)
open Silmaril.SQLite.Relational.Compiler (NarrowParserSig CompilerSig InterpreterSig
  pipelineFromAST NarrowParserRefines NarrowParserWider CompilerRefines InterpreterRefines
  pipelineFromAST_monotone)

variable {Text AST Catalog Code DB Result CompileError InterpError : Type}

-- ============================================================
-- § 1. Parse evaluation and monotonicity
-- ============================================================

@[simp] theorem parseCatastrophic_of_some
    {narrow : NarrowParserSig Text AST} {text : Text} {ast : AST}
    (h : narrow.parse? text = some ast) :
    parseCatastrophic narrow text = Catastrophic.pure ast := by
  simp [parseCatastrophic, h]

@[simp] theorem parseCatastrophic_of_none
    {narrow : NarrowParserSig Text AST} {text : Text}
    (h : narrow.parse? text = none) :
    parseCatastrophic narrow text = ⊤ := by
  simp [parseCatastrophic, h]

/-- A wider parser (one satisfying `NarrowParserRefines narrower wider`)
gives a tighter (lower) catastrophic parse outcome at every input.
Where the narrower parser has UB (`⊤`), anything is below it. Where
the narrower parser is defined, the wider one agrees by the refinement
condition. -/
theorem parseCatastrophic_mono
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider) (text : Text) :
    parseCatastrophic wider text ≤ parseCatastrophic narrower text := by
  cases hN : narrower.parse? text with
  | none => simp [parseCatastrophic, hN]
  | some ast =>
    have hW : wider.parse? text = some ast := by
      rcases hR text with h | h <;> simp_all
    simp [parseCatastrophic, hN, hW]

-- ============================================================
-- § 2. Pipeline evaluation
-- ============================================================

theorem narrowPipelineCatastrophic_of_some
    {narrow : NarrowParserSig Text AST}
    {compiler : CompilerSig AST Catalog Code CompileError}
    {interpreter : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB} {text : Text} {ast : AST}
    (h : narrow.parse? text = some ast) :
    narrowPipelineCatastrophic narrow compiler interpreter catalog db text =
    Catastrophic.pure (pipelineFromAST compiler interpreter catalog db ast) := by
  have hP : parseCatastrophic narrow text = Catastrophic.pure ast :=
    parseCatastrophic_of_some h
  simp only [narrowPipelineCatastrophic, hP, Catastrophic.pure_bind, astContinuation]

theorem narrowPipelineCatastrophic_of_none
    {narrow : NarrowParserSig Text AST}
    {compiler : CompilerSig AST Catalog Code CompileError}
    {interpreter : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB} {text : Text}
    (h : narrow.parse? text = none) :
    narrowPipelineCatastrophic narrow compiler interpreter catalog db text = ⊤ := by
  simp only [narrowPipelineCatastrophic, parseCatastrophic_of_none h, Catastrophic.bind_top]

-- ============================================================
-- § 3. Pipeline monotonicity
-- ============================================================

/-- A wider parser gives a tighter (lower) catastrophic pipeline outcome.
Proof: `parseCatastrophic_mono` for the first stage, `le_refl` for the
shared AST continuation, composed via `Catastrophic.bind_mono`. -/
theorem narrowPipelineCatastrophic_mono
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (text : Text) :
    narrowPipelineCatastrophic wider compiler interpreter catalog db text ≤
    narrowPipelineCatastrophic narrower compiler interpreter catalog db text :=
  Catastrophic.bind_mono (parseCatastrophic_mono hR text) (fun _ => le_refl _)

/-- Pipeline monotonicity lifted to `CatastrophicQuery`. -/
theorem narrowPipelineCatastrophicQuery_mono
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) :
    narrowPipelineCatastrophicQuery wider compiler interpreter catalog ≤
    narrowPipelineCatastrophicQuery narrower compiler interpreter catalog :=
  fun db text => narrowPipelineCatastrophic_mono hR compiler interpreter catalog db text

-- ============================================================
-- § 4. Defined domain agreement (ordinary errors maintained)
-- ============================================================

/-- On the shared defined domain (where both parsers return the same AST),
the pipeline outcomes are identical. Ordinary errors from compile/interpret
are part of the defined outcome—not UB—and are maintained exactly. -/
theorem narrowPipelineCatastrophic_agree_on_defined
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider)
    {compiler : CompilerSig AST Catalog Code CompileError}
    {interpreter : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB} {text : Text} {ast : AST}
    (hN : narrower.parse? text = some ast) :
    narrowPipelineCatastrophic wider compiler interpreter catalog db text =
    narrowPipelineCatastrophic narrower compiler interpreter catalog db text := by
  have hW : wider.parse? text = some ast := by
    rcases hR text with h | h <;> simp_all
  rw [narrowPipelineCatastrophic_of_some hN, narrowPipelineCatastrophic_of_some hW]

-- ============================================================
-- § 5. Error–UB separation
-- ============================================================

/-- Ordinary pipeline errors (from compile or interpret) are part of the
defined behavior, not UB. The AST continuation is always a defined
singleton, never `⊤`. -/
theorem astContinuation_ne_top
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (ast : AST) :
    astContinuation compiler interpreter catalog db ast ≠ ⊤ :=
  WithTop.coe_ne_top

/-- At a parsed input, the pipeline outcome is defined (never UB), even
when the pipeline returns an error. UB comes only from unparsed inputs. -/
theorem narrowPipelineCatastrophic_ne_top_of_some
    {narrow : NarrowParserSig Text AST}
    {compiler : CompilerSig AST Catalog Code CompileError}
    {interpreter : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB} {text : Text} {ast : AST}
    (h : narrow.parse? text = some ast) :
    narrowPipelineCatastrophic narrow compiler interpreter catalog db text ≠ ⊤ := by
  rw [narrowPipelineCatastrophic_of_some h]
  exact WithTop.coe_ne_top

-- ============================================================
-- § 6. Bind and composition monotonicity
-- ============================================================

/-- Composing two catastrophic stages preserves refinement in both stages.
If the first stage refines and the continuation refines, the composed
result refines. Direct application of `Catastrophic.bind_mono`. -/
theorem catastrophic_pipeline_bind_mono {A B : Type}
    {first₁ first₂ : Catastrophic A} {second₁ second₂ : A → Catastrophic B}
    (hFirst : first₁ ≤ first₂) (hSecond : ∀ a, second₁ a ≤ second₂ a) :
    Catastrophic.bind first₁ second₁ ≤ Catastrophic.bind first₂ second₂ :=
  Catastrophic.bind_mono hFirst hSecond

-- ============================================================
-- § 7. Component substitution
-- ============================================================

/-- Extensionally equal compiler and interpreter produce the same
catastrophic pipeline. Uses `pipelineFromAST_monotone` for the
continuation equality. -/
theorem narrowPipelineCatastrophic_component_eq
    {narrow : NarrowParserSig Text AST}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB}
    (hC : CompilerRefines catalog implC specC)
    (hI : InterpreterRefines db implI specI) (text : Text) :
    narrowPipelineCatastrophic narrow implC implI catalog db text =
    narrowPipelineCatastrophic narrow specC specI catalog db text := by
  simp only [narrowPipelineCatastrophic]
  congr 1
  funext ast
  simp only [astContinuation, pipelineFromAST_monotone hC hI]

-- ============================================================
-- § 8. Pass-through state: monotonicity and projection
-- ============================================================

/-- The state-paired catastrophic pipeline is monotone in the parser,
just as the pure version. The state passes through unchanged, so
monotonicity reduces to the same `NarrowParserRefines` condition.
(Pass-through pairing, not mutable `StateT`.) -/
theorem narrowStatefulCatastrophic_mono
    {σ : Type}
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider)
    (compiler : CompilerSig AST Catalog Code CompileError)
    (interpreter : InterpreterSig Code DB Result InterpError)
    (catalog : Catalog) (db : DB) (state : σ) (text : Text) :
    narrowStatefulCatastrophic wider compiler interpreter catalog db state text ≤
    narrowStatefulCatastrophic narrower compiler interpreter catalog db state text := by
  simp only [narrowStatefulCatastrophic]
  cases hN : narrower.parse? text with
  | none => exact le_top
  | some ast =>
    have hW : wider.parse? text = some ast := by
      rcases hR text with h | h <;> simp_all
    simp [hW]

/-- Projecting the unchanged state away from the state-paired pipeline
agrees with the pure pipeline on parsed inputs. This shows the
pass-through pairing embeds the pure pipeline faithfully. -/
theorem narrowStatefulCatastrophic_proj
    {σ : Type}
    {narrow : NarrowParserSig Text AST}
    {compiler : CompilerSig AST Catalog Code CompileError}
    {interpreter : InterpreterSig Code DB Result InterpError}
    {catalog : Catalog} {db : DB} {state : σ} {text : Text} {ast : AST}
    (h : narrow.parse? text = some ast) :
    Catastrophic.map Prod.fst
      (narrowStatefulCatastrophic narrow compiler interpreter catalog db state text) =
    narrowPipelineCatastrophic narrow compiler interpreter catalog db text := by
  have hSt : narrowStatefulCatastrophic narrow compiler interpreter catalog db state text =
      Catastrophic.defined {(pipelineFromAST compiler interpreter catalog db ast, state)} := by
    simp [narrowStatefulCatastrophic, h]
  rw [hSt, narrowPipelineCatastrophic_of_some h]
  simp [Catastrophic.map_defined, Set.image_singleton, Catastrophic.pure]

-- ============================================================
-- § 9. NarrowParserRefines implies Wider
-- ============================================================

/-- `NarrowParserRefines` is the strictly stronger condition: it implies
`NarrowParserWider`, which requires only domain containment without
agreement on the overlap. -/
theorem NarrowParserRefines.toWider
    {narrower wider : NarrowParserSig Text AST}
    (hR : NarrowParserRefines narrower wider) :
    NarrowParserWider narrower wider :=
  fun text h => (hR text).elim id (fun hEq => hEq.trans h)

end Silmaril.SQLite.Relational.Compiler.UB
