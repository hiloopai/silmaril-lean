module

public import Silmaril.Logic.Milawa.Level4.SplitExtensions.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level3.Thms
import Silmaril.Logic.Milawa.Level4.AuxSplit.Thms
import Silmaril.Logic.Milawa.Level4.Wrapper.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.SplitExtensions.Proofs

open Formula (por)
open AuxSplit (Branches literal result thenFormula elseFormula)
open Level1 (Derives)
open Silmaril.Milawa.Level4.Proofs.Propositional

private theorem extractedShape {rule : Rule} {claim : Formula} {premises : List Formula}
    {shape : Shape} (found : extract rule claim premises = some shape) :
    rule = shape.rule ∧ claim = shape.claim := by
  unfold extract at found
  split at found <;> cases found <;> exact ⟨rfl, rfl⟩

theorem sourceOk_iff (rule : Rule) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk rule claim premises extrasNil = true ↔ SourceGuard rule claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨nilOk, checked⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨nilOk, ?_⟩
    cases found : extract rule claim premises with
    | none => simp [found] at checked
    | some shape =>
      obtain ⟨tag, result⟩ := extractedShape found
      exact ⟨shape, tag, result, by simpa [found] using checked⟩
  · rintro ⟨nilOk, shape, rfl, rfl, rfl⟩
    cases shape <;> simp [sourceOk, extract, Shape.rule, Shape.claim, Shape.premises,
      literal, AuxSplit.ifTerm, iffTrue, iffTerm, Object.nil, Object.truth, nilOk]

private theorem fixedStep {ctx : Context} (ready : Level3.SourceContext ctx)
    (schema : Level3.Fixed.Schema) (env : Level3.Fixed.Env)
    (found : Level3.fixedRuleFor schema.name = some schema)
    (fixed : Level3.Variadic.ofName schema.name = none)
    (syn : (schema.result.eval env).syntaxOk = true)
    (supplied : schema.checkSupplied ctx env = true)
    (children : ∀ f ∈ schema.premises.map (Level3.Fixed.FormulaPattern.eval env), Derives ctx f) :
    Derives ctx (schema.result.eval env) := by
  apply Level3.step_derives ready (method := .unsupported schema.name) (extras := .none) _ children
  apply (Level3.step_iff_source _ _ _ _ _).mpr
  simpa only [Level3.SourceStep, fixed, found] using
    And.intro syn (show schema.SourceAccepts ctx schema.name _ _ .none from
      ⟨rfl, rfl, env, rfl, rfl, supplied⟩)

/-- Instantiate the four Level 3 steps used in the source's derived
substitution, under a single disjunct shared by both inputs. -/
private theorem doubleNegate {ctx : Context} (ready : Level3.SourceContext ctx)
    {a b : Term} {p : Formula} (branch : Derives ctx (por p (literal b)))
    (rel : Derives ctx (iffTrue a b)) : Derives ctx (por p (literal a)) := by
  let truth : Term := .quote .truth
  have pw := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed branch)).1
  have ⟨ps, bs⟩ : p.syntaxOk = true ∧ b.syntaxOk = true := by
    simpa [literal, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk, Term.wellFormed]
      using syntaxOk branch
  have ⟨asyn, _⟩ : a.syntaxOk = true ∧ b.syntaxOk = true := by
    simpa [iffTrue, iffTerm, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk,
      Term.wellFormed, Arguments.wellFormed, functionName] using syntaxOk rel
  let env : Term → Level3.Fixed.Env := fun term => ⟨fun _ => term, fun _ => p⟩
  have bt : Derives ctx (por p (iffTrue b truth)) := by
    refine fixedStep ready Level3.Fixed.build_disjoined_iff_t_from_not_pequal_nil
      (env b) rfl rfl ?_ rfl ?_
    · change (por p (iffTrue b truth)).syntaxOk = true
      simpa [iffTrue, iffTerm, truth, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk,
        Term.wellFormed, Arguments.wellFormed, functionName] using And.intro ps bs
    · change ∀ f ∈ [por p (literal b)], Derives ctx f
      simpa using branch
  have aTrue : Derives ctx (por p (iffTrue a truth)) := by
    let trans : Level3.Fixed.Env :=
      ⟨fun key => if key = "A" then a else if key = "B" then b else truth, fun _ => p⟩
    refine fixedStep ready Level3.Fixed.build_disjoined_transitivity_of_iff trans rfl rfl ?_ rfl ?_
    · change (por p (iffTrue a truth)).syntaxOk = true
      simpa [iffTrue, iffTerm, truth, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk,
        Term.wellFormed, Arguments.wellFormed, functionName] using And.intro ps asyn
    · intro f mem
      change f ∈ [por p (iffTrue a b), por p (iffTrue b truth)] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact expand pw ps rel
      · exact bt
  have nonNil : Derives ctx (por p (literal (iffTerm a truth))) := by
    refine fixedStep ready Level3.Fixed.build_disjoined_not_nil_from_t
      (env (iffTerm a truth)) rfl rfl ?_ rfl ?_
    · change (por p (literal (iffTerm a truth))).syntaxOk = true
      simpa [literal, iffTerm, truth, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk,
        Term.wellFormed, Arguments.wellFormed, functionName] using And.intro ps asyn
    · change ∀ f ∈ [por p (iffTrue a truth)], Derives ctx f
      simpa using aTrue
  refine fixedStep ready Level3.Fixed.build_disjoined_not_pequal_nil_from_iff_t
    (env a) rfl rfl ?_ rfl ?_
  · change (por p (literal a)).syntaxOk = true
    simpa [literal, Formula.syntaxOk, Formula.wellFormed, Term.syntaxOk, Term.wellFormed]
      using And.intro ps asyn
  · change ∀ f ∈ [por p (literal (iffTerm a truth))], Derives ctx f
    simpa using nonNil

private theorem positiveOne {ctx : Context} {b : Branches} {p q : Formula}
    (ready : SourceContext ctx)
    (ht : Derives ctx (por (por (literal (AuxSplit.notTerm b.test)) (por (literal b.yes) p)) q))
    (he : Derives ctx (por (por (literal b.test) (por (literal b.no) p)) q)) :
    Derives ctx (por (por (result false b) p) q) := by
  have first := assoc (disjoinedRightAssoc (rightAssoc ht))
  have second := assoc (disjoinedRightAssoc (rightAssoc he))
  let shape : AuxSplit.Shape := .positiveWithTail (por p q)
  have guard : AuxSplit.sourceOk shape.method (shape.claim b) (shape.premises b) true = true :=
    (AuxSplit.sourceOk_iff _ _ _ _).mpr ⟨rfl, shape, b, rfl, rfl, rfl⟩
  apply assoc
  apply AuxSplit.derives ((checkContext_iff ctx).mpr ready) guard
  intro f mem
  change f ∈ [por (thenFormula false b) (por p q), por (elseFormula false b) (por p q)] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact first
  · exact second

theorem derives {ctx : Context} {rule : Rule} {claim : Formula}
    {premises : List Formula} {extrasNil : Bool} (ready : SourceContext ctx)
    (accepted : sourceOk rule claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Derives ctx child) : Derives ctx claim := by
  obtain ⟨_, shape, _, rfl, rfl⟩ := (sourceOk_iff _ _ _ _).mp accepted
  cases shape with
  | doubleNegateOne a b p q =>
    exact assoc (commute (doubleNegate (SourceContext.toLevel3 ready) (b := b)
      (commute (rightAssoc (children _ (by simp [Shape.premises]))))
      (children _ (by simp [Shape.premises]))))
  | doubleNegateTwo a b p =>
    exact commute (doubleNegate (SourceContext.toLevel3 ready) (b := b)
      (commute (children _ (by simp [Shape.premises]))) (children _ (by simp [Shape.premises])))
  | positiveOne b p q =>
    exact positiveOne ready (children _ (by simp [Shape.premises]))
      (children _ (by simp [Shape.premises]))

end Silmaril.Milawa.Level4.SplitExtensions.Proofs
