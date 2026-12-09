module

public import Silmaril.Logic.Milawa.Level4.AuxSplit.Defs
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level4.Propositional

public section

namespace Silmaril.Milawa.Level4.AuxSplit.Proofs

open Formula (por pnot)
open Level1 (Derives)
open Silmaril.Milawa.Level4.Proofs.Propositional

private theorem matchClaim_iff {method : String} {claim : Formula} {shape : Shape} {b : Branches} :
    matchClaim method claim = some (shape, b) ↔ method = shape.method ∧ claim = shape.claim b := by
  constructor
  · intro matched
    unfold matchClaim at matched
    split at matched <;> cases matched <;> exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    cases shape <;> rfl

theorem sourceOk_iff (method : String) (claim : Formula) (premises : List Formula)
    (extrasNil : Bool) :
    sourceOk method claim premises extrasNil = true ↔ SourceGuard method claim premises extrasNil := by
  constructor
  · intro ok
    obtain ⟨nilOk, checked⟩ := Bool.and_eq_true_iff.mp ok
    cases extracted : matchClaim method claim with
    | none => simp [extracted] at checked
    | some args =>
      obtain ⟨shape, b⟩ := args
      obtain ⟨tag, resultEq⟩ := matchClaim_iff.mp extracted
      exact ⟨nilOk, shape, b, tag, resultEq, by simpa [extracted] using checked⟩
  · rintro ⟨nilOk, shape, b, tag, resultEq, premisesEq⟩
    simp [sourceOk, nilOk, matchClaim_iff.mpr ⟨tag, resultEq⟩, premisesEq]

variable {ctx : Context} {b : Branches} {negative : Bool} {p : Formula}

private def implication (negative : Bool) (b : Branches) : Formula :=
  por (pnot (thenFormula negative b)) (por (pnot (elseFormula negative b)) (result negative b))

private theorem instanceProof (facts : Wrapper.Facts ctx)
    (thenWf : (thenFormula negative b).wellFormed ctx.hasArity = true)
    (elseWf : (elseFormula negative b).wellFormed ctx.hasArity = true)
    (thenSyn : (thenFormula negative b).syntaxOk = true)
    (elseSyn : (elseFormula negative b).syntaxOk = true) :
    Derives ctx (implication negative b) := by
  let source := if negative then Wrapper.negativeSplitTheorem else Wrapper.positiveSplitTheorem
  let sigma : Substitution := [("X", b.test), ("Y", b.yes), ("Z", b.no)]
  have inTable : source ∈ ctx.theorems := by
    apply facts.theorems
    cases negative <;> simp [source, Wrapper.requiredTheorems, Wrapper.addedTheorems]
  have ifArity := facts.ifArity
  have notArity := facts.notArity
  have sourceSyn : source.syntaxOk = true := by cases negative <;> decide
  have sourceWf : source.wellFormed ctx.hasArity = true := by
    cases negative <;>
      simp [source, Wrapper.negativeSplitTheorem, Wrapper.positiveSplitTheorem, Formula.wellFormed,
        Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName, variableName,
        ifArity, notArity]
  have fromTable : Derives ctx source :=
    .step (method := .theorem) (premises := []) (extras := .none)
      (by simp [Level1.step, sourceSyn, sourceWf, inTable]) (by simp)
  have syntaxFacts : b.test.syntaxOk = true ∧ b.yes.syntaxOk = true ∧ b.no.syntaxOk = true := by
    cases negative <;>
      simp [elseFormula, thenFormula, notTerm, choosePolarity, literal, Formula.syntaxOk,
        Formula.wellFormed, Term.wellFormed, Arguments.wellFormed, functionName] at thenSyn elseSyn
    all_goals exact ⟨thenSyn.1, thenSyn.2, elseSyn.2⟩
  have arityFacts :
      b.test.wellFormed ctx.hasArity (fun _ => true) = true ∧
      b.yes.wellFormed ctx.hasArity (fun _ => true) = true ∧
      b.no.wellFormed ctx.hasArity (fun _ => true) = true := by
    cases negative <;>
      simp [elseFormula, thenFormula, notTerm, choosePolarity, literal, Formula.wellFormed,
        Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName, notArity]
        at thenWf elseWf
    all_goals exact ⟨thenWf.1, thenWf.2, elseWf.2⟩
  have syntaxResult : (result negative b).syntaxOk = true := by
    cases negative <;>
      simpa [result, choosePolarity, literal, ifTerm, notTerm, Formula.syntaxOk, Formula.wellFormed,
        Term.syntaxOk, Term.wellFormed, Arguments.wellFormed, functionName] using syntaxFacts
  have wfResult : (result negative b).wellFormed ctx.hasArity = true := by
    cases negative <;>
      simpa [result, choosePolarity, literal, ifTerm, notTerm, Formula.wellFormed, Term.wellFormed,
        Arguments.wellFormed, Arguments.length, functionName, notArity, ifArity] using arityFacts
  have resultSyn : (implication negative b).syntaxOk = true := by
    change ((thenFormula negative b).syntaxOk && ((elseFormula negative b).syntaxOk &&
      (result negative b).syntaxOk)) = true
    simp [thenSyn, elseSyn, syntaxResult]
  have wf : (implication negative b).wellFormed ctx.hasArity = true := by
    simp [implication, Formula.wellFormed, thenWf, elseWf, wfResult]
  have substitute : source.substitute sigma = implication negative b := by
    cases negative <;> rfl
  have substOk : substitutionOk sigma = true := by
    simp [sigma, substitutionOk, variableName, syntaxFacts.1, syntaxFacts.2.1, syntaxFacts.2.2]
  refine .step (method := .instantiation) (premises := [source]) (extras := .substitution sigma)
    (by simp [Level1.step, resultSyn, wf, substOk, substitute]) ?_
  intro claim mem
  exact (List.mem_singleton.mp mem).symm ▸ fromTable

private theorem splitPlain (facts : Wrapper.Facts ctx)
    (ht : Derives ctx (thenFormula negative b)) (he : Derives ctx (elseFormula negative b)) :
    Derives ctx (result negative b) := by
  have imp := instanceProof facts (Level1.derives_wellFormed ht) (Level1.derives_wellFormed he)
    (syntaxOk ht) (syntaxOk he)
  exact applyImplication he (applyImplication ht imp)

private theorem splitDisjoined (facts : Wrapper.Facts ctx)
    (ht : Derives ctx (por p (thenFormula negative b)))
    (he : Derives ctx (por p (elseFormula negative b))) :
    Derives ctx (por p (result negative b)) := by
  have ⟨pw, tw⟩ := Bool.and_eq_true_iff.mp (Level1.derives_wellFormed ht)
  have ew := (Bool.and_eq_true_iff.mp (Level1.derives_wellFormed he)).2
  have ⟨ps, ts⟩ := Bool.and_eq_true_iff.mp (syntaxOk ht)
  have es := (Bool.and_eq_true_iff.mp (syntaxOk he)).2
  exact applyDisjoined he (applyDisjoined ht (expand pw ps (instanceProof facts tw ew ts es)))

theorem derives {method : String} {claim : Formula} {premises : List Formula} {extrasNil : Bool}
    (facts : Wrapper.Facts ctx) (localOk : sourceOk method claim premises extrasNil = true)
    (children : ∀ child ∈ premises, Derives ctx child) : Derives ctx claim := by
  obtain ⟨_, shape, b, _, rfl, rfl⟩ := (sourceOk_iff method claim premises extrasNil).mp localOk
  cases shape
  · exact splitPlain facts (children _ (by simp [Shape.premises]))
      (children _ (by simp [Shape.premises]))
  · apply commute
    exact splitDisjoined facts (commute (children _ (by simp [Shape.premises])))
      (commute (children _ (by simp [Shape.premises])))
  · exact splitPlain facts (children _ (by simp [Shape.premises]))
      (children _ (by simp [Shape.premises]))
  · exact splitDisjoined facts (children _ (by simp [Shape.premises]))
      (children _ (by simp [Shape.premises]))

end Silmaril.Milawa.Level4.AuxSplit.Proofs
