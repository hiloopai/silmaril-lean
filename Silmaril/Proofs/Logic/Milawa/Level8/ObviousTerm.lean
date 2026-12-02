module

public import Silmaril.Logic.Milawa.Level8.ObviousTerm.Defs
public import Silmaril.Logic.Milawa.Level8.Inference.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8.ObviousTerm.Proofs

open Level1 (Appeal)
open Inference
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

theorem negativeNil_iff (term : Term) :
    negativeNil term = true ↔ ∃ form : NonquotedObvious, term = form.term := by
  constructor
  · intro guard
    unfold negativeNil at guard
    split at guard
    · exact ⟨.notNil, rfl⟩
    · exact ⟨.ifNil, rfl⟩
    · exact ⟨.equalNil, rfl⟩
    · exact ⟨.iffNil, rfl⟩
    · contradiction
  · rintro ⟨form, rfl⟩
    cases form <;> rfl

theorem not_nil_from_t {ctx : Context} {common : Option Formula} {term : Term} {proof : Appeal}
    (commonWF : ∀ p ∈ common.toList, p.wellFormed ctx.hasArity = true)
    (termWF : termAtbl ctx term = true) (fact : notTOrNotNil ∈ ctx.theorems)
    (accepted : Level1.level.Accepts ctx proof (under common (.pequal term truthTerm))) :
    Level1.level.Accepts ctx (notNilFromT common term proof) (under common (literal term)) := by
  let sigma : Substitution := [("X", term)]
  have wf : (notTOrNotNil.substitute sigma).wellFormed ctx.hasArity = true :=
    Bool.and_eq_true_iff.mpr ⟨pequal_formed termWF rfl, pequal_formed termWF rfl⟩
  have rule : Level1.level.Accepts ctx (theoremInstance notTOrNotNil sigma)
      (∼(.pequal term truthTerm) ⋎ literal term) :=
    checked_theoremInstance fact rfl sigma
      (by simp [sigma, substitutionOk, variableName, term_syntax_of_atbl termWF]) wf
  exact consume_checked common (.pequal term truthTerm) (literal term) false accepted
    (add_hypbox common commonWF rule)

private theorem call_arity {ctx : Context} {name : String} {args : Arguments}
    (wf : termAtbl ctx (.call name args) = true) : ctx.hasArity name args.length = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wf).1).2

private theorem not_nil_truth {ctx : Context}
    (wf : termAtbl ctx (notTerm nilTerm) = true)
    (ifArity : ctx.hasArity "IF" 3 = true) (definition : definitionOfNot ∈ ctx.axioms)
    (transitivity : transitivityOfPequal ∈ ctx.theorems) :
    Level1.level.Accepts ctx
      (transitivePequal none (notTerm nilTerm) (ifTerm nilTerm nilTerm truthTerm) truthTerm
        (axiomInstance definitionOfNot [("X", nilTerm)])
        (node .baseEval (.pequal (ifTerm nilTerm nilTerm truthTerm) truthTerm)))
      (.pequal (notTerm nilTerm) truthTerm) := by
  let reduced := ifTerm nilTerm nilTerm truthTerm
  have notArity : ctx.hasArity "NOT" 1 = true := call_arity wf
  have formWF : definitionOfNot.wellFormed ctx.hasArity = true := by
    let varX := Term.var "X"
    change (Formula.pequal (notTerm varX) (ifTerm varX nilTerm truthTerm)).wellFormed ctx.hasArity = true
    simp [varX, notTerm, ifTerm, nilTerm, truthTerm, Formula.wellFormed,
      Term.wellFormed, Arguments.wellFormed, Arguments.length, notArity, ifArity,
      functionName, variableName]
  have reducedWF : termAtbl ctx reduced = true := by
    simp [reduced, ifTerm, termAtbl, nilTerm, truthTerm, Term.wellFormed,
      Arguments.wellFormed, Arguments.length, functionName, ifArity]
  have unfolded : Level1.level.Accepts ctx (axiomInstance definitionOfNot [("X", nilTerm)])
      (.pequal (notTerm nilTerm) reduced) :=
    checked_axiomInstance definition formWF _ rfl (pequal_formed wf reducedWF)
  have evaluated : Level1.level.Accepts ctx (node .baseEval (.pequal reduced truthTerm))
      (.pequal reduced truthTerm) :=
    base_eval reducedWF rfl
  exact transitive_pequal (common := none) (by simp) wf reducedWF rfl transitivity unfolded evaluated

theorem nonquoted_accepted {ctx : Context} (form : NonquotedObvious)
    (wf : termAtbl ctx form.term = true) (facts : form.Facts ctx) :
    Level1.level.Accepts ctx (obviousWitness form.term) (literal form.term) := by
  have fromT {proof : Appeal} (accepted : Level1.level.Accepts ctx proof (.pequal form.term truthTerm)) :
      Level1.level.Accepts ctx (notNilFromT none form.term proof) (literal form.term) :=
    not_nil_from_t (common := none) (by simp) wf facts.1 accepted
  cases form with
  | notNil =>
    obtain ⟨ifArity, definition, transitivity⟩ := facts.2
    exact fromT (not_nil_truth wf ifArity definition transitivity)
  | ifNil => exact fromT (base_eval wf rfl)
  | equalNil => exact fromT (base_eval wf rfl)
  | iffNil =>
    have arity : ctx.hasArity "IFF" 2 = true := call_arity wf
    have schemaWF : reflexivityOfIff.wellFormed ctx.hasArity = true := by
      change (relation true (.var "X") (.var "X")).wellFormed ctx.hasArity = true
      simp [relation, binary, truthTerm, Formula.wellFormed, Term.wellFormed,
        Arguments.wellFormed, Arguments.length, functionName, variableName, arity]
    have reflexive : Level1.level.Accepts ctx
        (theoremInstance reflexivityOfIff [("X", nilTerm)]) (.pequal NonquotedObvious.iffNil.term truthTerm) :=
      checked_theoremInstance facts.2 schemaWF _ rfl (pequal_formed wf rfl)
    exact fromT reflexive

private theorem quoted_accepted {ctx : Context} {value : Object}
    (arity : ctx.hasArity "EQUAL" 2 = true) (isObvious : obvious (.quote value) = true)
    (facts : QuotedFacts ctx value) :
    Level1.level.Accepts ctx (obviousWitness (.quote value)) (literal (.quote value)) := by
  by_cases truth : value = .truth
  · subst value
    have fact : literal truthTerm ∈ ctx.axioms := by simpa [QuotedFacts] using facts
    simpa [obviousWitness, truthTerm] using checked_axiom fact rfl
  · have different : value ≠ .nil := by simpa [obvious] using isObvious
    have ⟨equalFact, notTFact⟩ : equalWhenSame ∈ ctx.axioms ∧ notTOrNotNil ∈ ctx.theorems := by
      simpa [QuotedFacts, truth] using facts
    simpa [obviousWitness, truth] using quote_non_nil arity different equalFact notTFact

theorem obvious_accepted {ctx : Context} {term : Term}
    (arity : ctx.hasArity "EQUAL" 2 = true) (isObvious : obvious term = true)
    (wf : termAtbl ctx term = true) (facts : ObviousFacts ctx term) :
    Level1.level.Accepts ctx (obviousWitness term) (literal term) := by
  by_cases nonquoted : negativeNil term = true
  · obtain ⟨form, rfl, requirements⟩ := by simpa [ObviousFacts, nonquoted] using facts
    exact nonquoted_accepted form wf requirements
  · obtain ⟨value, rfl, requirements⟩ := by simpa [ObviousFacts, nonquoted] using facts
    exact quoted_accepted arity isObvious requirements

end Silmaril.Milawa.Level8.ObviousTerm.Proofs
