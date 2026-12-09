module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs

/-!
# Compiler contracts: monotonicity, composition, and narrow-parser refinement

All theorems are over pure `Except`-returning components with extensional
equality as the refinement relation. No blanket lattice; monotonicity is
pointwise for specific component substitutions.

Proved (all axiom-free):

**AST-level (compile→interpret):**

* `pipelineFromAST_monotone`: compiler + interpreter agreement →
  `pipelineFromAST` agreement.
* `pipelineFromASTRel_refines`: `QueryRel` refinement at the AST level.
* `compilationSoundAST_of_refines`: AST-level soundness preserved by
  component substitution.

**Text-level (parse→compile→interpret):**

* `pipeline_monotone`: all three components agree → `pipeline` agrees.
* `pipelineRel_refines`: `QueryRel` refinement at the text level.
* `compilation_sound_of_pipeline_refines`: text-level soundness preserved
  by component substitution.

**Narrow parser refinement preorder:**

* `NarrowParserRefines.refl`, `.trans`: reflexivity and transitivity.
* `NarrowParserWider.monotone_agree`: a wider parser is defined wherever
  the narrower one is.
* `narrow_unspecified_not_error`: `none` from a narrow parser precludes
  `some ast` for any `ast`.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler

open Silmaril.Relational (QueryRel)

-- ============================================================
-- § 1. AST-level monotonicity
-- ============================================================

/-- When compiler and interpreter agree extensionally, `pipelineFromAST`
agrees at every AST input. -/
theorem pipelineFromAST_monotone
    {AST Catalog Code DB Result CompileError InterpError : Type}
    {catalog : Catalog} {db : DB}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    (hC : CompilerRefines catalog implC specC)
    (hI : InterpreterRefines db implI specI) :
    ∀ ast,
      pipelineFromAST implC implI catalog db ast =
      pipelineFromAST specC specI catalog db ast := by
  intro ast
  unfold pipelineFromAST
  rw [hC ast]
  match specC.compile catalog ast with
  | .error _ => rfl
  | .ok code =>
    simp only
    rw [hI code]

/-- AST-level `QueryRel` refinement from component equality. -/
theorem pipelineFromASTRel_refines
    {AST Catalog Code DB Result CompileError InterpError : Type}
    {catalog : Catalog}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    (hC : CompilerRefines catalog implC specC)
    (hI : ∀ db, InterpreterRefines db implI specI) :
    (pipelineFromASTRel implC implI catalog).Refines
      (pipelineFromASTRel specC specI catalog) := by
  intro db ast result h
  simp only [pipelineFromASTRel, QueryRel.ofTotal] at h ⊢
  rw [← h]
  exact (pipelineFromAST_monotone hC (hI db) ast).symm

/-- AST-level soundness is preserved by component substitution. -/
theorem compilationSoundAST_of_refines
    {AST Catalog Code DB Result CompileError InterpError : Type}
    {catalog : Catalog}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    {relSpec : QueryRel DB AST Result}
    (sound : CompilationSoundAST specC specI catalog relSpec)
    (hC : CompilerRefines catalog implC specC)
    (hI : ∀ db, InterpreterRefines db implI specI) :
    CompilationSoundAST implC implI catalog relSpec := by
  intro db ast result h
  apply sound
  rw [← pipelineFromAST_monotone hC (hI db) ast]
  exact h

-- ============================================================
-- § 2. Text-level monotonicity
-- ============================================================

/-- When all three components agree extensionally, the text-level pipeline
agrees at every input. Uses `pipelineFromAST_monotone` for the AST tail. -/
theorem pipeline_monotone
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    {catalog : Catalog} {db : DB}
    {implP specP : ParserSig Text AST ParseError}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    (refines : PipelineRefines catalog db implP specP implC specC implI specI) :
    ∀ text,
      pipeline implP implC implI catalog db text =
      pipeline specP specC specI catalog db text := by
  intro text
  obtain ⟨hP, hC, hI⟩ := refines
  unfold pipeline
  rw [hP text]
  match specP.parse text with
  | .error _ => rfl
  | .ok ast =>
    simp only
    rw [pipelineFromAST_monotone hC hI ast]

/-- Text-level `QueryRel` refinement from component equality. -/
theorem pipelineRel_refines
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    {catalog : Catalog}
    {implP specP : ParserSig Text AST ParseError}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    (hP : ParserRefines implP specP)
    (hC : CompilerRefines catalog implC specC)
    (hI : ∀ db, InterpreterRefines db implI specI) :
    (pipelineRel implP implC implI catalog).Refines
      (pipelineRel specP specC specI catalog) := by
  intro db text result h
  simp only [pipelineRel, QueryRel.ofTotal] at h ⊢
  rw [← h]
  exact (pipeline_monotone ⟨hP, hC, hI db⟩ text).symm

/-- Text-level soundness is preserved by component substitution. -/
theorem compilation_sound_of_pipeline_refines
    {Text AST Catalog Code DB Result ParseError CompileError InterpError : Type}
    {catalog : Catalog}
    {implP specP : ParserSig Text AST ParseError}
    {implC specC : CompilerSig AST Catalog Code CompileError}
    {implI specI : InterpreterSig Code DB Result InterpError}
    {relSpec : QueryRel DB Text Result}
    (sound : CompilationSound specP specC specI catalog relSpec)
    (hP : ParserRefines implP specP)
    (hC : CompilerRefines catalog implC specC)
    (hI : ∀ db, InterpreterRefines db implI specI) :
    CompilationSound implP implC implI catalog relSpec := by
  intro db text result h
  apply sound
  rw [← pipeline_monotone ⟨hP, hC, hI db⟩ text]
  exact h

-- ============================================================
-- § 3. Narrow parser refinement preorder
-- ============================================================

theorem NarrowParserRefines.refl
    {Text AST : Type} (p : NarrowParserSig Text AST) :
    NarrowParserRefines p p :=
  fun _ => .inr rfl

theorem NarrowParserRefines.trans
    {Text AST : Type}
    {p q r : NarrowParserSig Text AST}
    (hpq : NarrowParserRefines p q) (hqr : NarrowParserRefines q r) :
    NarrowParserRefines p r := by
  intro text
  cases hpq text with
  | inl h => left; exact h
  | inr h =>
    cases hqr text with
    | inl hq => rw [h]; left; exact hq
    | inr hq => rw [h]; right; exact hq

-- ============================================================
-- § 4. Wider parser agreement on defined domain
-- ============================================================

/-- A wider parser is defined wherever the narrower one is. -/
theorem NarrowParserWider.monotone_agree
    {Text AST : Type}
    {narrower wider : NarrowParserSig Text AST}
    (h : NarrowParserWider narrower wider)
    {text : Text} {ast : AST}
    (defined : narrower.parse? text = some ast) :
    wider.parse? text ≠ none := by
  intro habs
  have := h text habs
  rw [this] at defined
  cases defined

-- ============================================================
-- § 5. Narrow parser: unspecified is not error
-- ============================================================

/-- When a narrow parser returns `none`, this is an unspecified form (the
parser's profile does not cover this input), not a real syntax error.
A real parse error must come from a parser that recognizes the form. -/
theorem narrow_unspecified_not_error
    {Text AST : Type}
    (narrow : NarrowParserSig Text AST)
    {text : Text} (h : narrow.parse? text = none) :
    ∀ ast, narrow.parse? text ≠ some ast := by
  intro ast habs
  rw [h] at habs
  cases habs

end Silmaril.SQLite.Relational.Compiler
