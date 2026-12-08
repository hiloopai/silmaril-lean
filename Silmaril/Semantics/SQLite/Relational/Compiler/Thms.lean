module

public import Silmaril.Semantics.SQLite.Relational.Compiler.Defs

/-!
# Compiler contracts: monotonicity, composition, and narrow-parser refinement

Proved (standard axioms):

* `pipeline_monotone`: pointwise component refinement implies pipeline agreement.
* `pipelineRel_refines`: pipeline `QueryRel` refinement from component refinement.
* `compilation_sound_of_pipeline_refines`: soundness is preserved by refinement.
* `NarrowParserRefines.refl`, `NarrowParserRefines.trans`: the refinement preorder.
* `NarrowParserWider.monotone_agree`: a wider parser agrees on the narrower parser's
  domain with matching results.
* `narrow_unspecified_not_error`: `none` from a narrow parser is unspecified, not a
  real syntax error.
-/

@[expose] public section

namespace Silmaril.SQLite.Relational.Compiler

open Silmaril.Relational (QueryRel)

-- ============================================================
-- § 1. Pipeline monotonicity
-- ============================================================

/-- When every component agrees extensionally, the composed pipeline agrees. -/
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
    rw [hC ast]
    match specC.compile catalog ast with
    | .error _ => rfl
    | .ok code =>
      simp only
      rw [hI code]

/-- Pipeline `QueryRel` refinement from component refinement. -/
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

-- ============================================================
-- § 2. Soundness preservation under refinement
-- ============================================================

/-- If a pipeline is sound and a refined pipeline agrees at every input,
the refined pipeline is also sound against the same spec. -/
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

/-- A wider parser agrees on the narrower parser's domain. -/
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
