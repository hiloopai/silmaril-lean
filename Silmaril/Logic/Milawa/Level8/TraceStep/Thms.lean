module

public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.TraceStep

public section

namespace Silmaril.Milawa.Level8

theorem hypbox_formed {ctx : Context} {box : Hypbox}
    (wf : box.atbl ctx = true) : ∀ f ∈ box.formula.toList, f.wellFormed ctx.hasArity = true :=
  Proofs.hypbox_formed wf

theorem relation_formed {ctx : Context} {iffp : Bool} {a b : Term}
    (arity : ctx.hasArity (if iffp then "IFF" else "EQUAL") 2 = true)
    (left : termAtbl ctx a = true) (right : termAtbl ctx b = true) :
    (relation iffp a b).wellFormed ctx.hasArity = true :=
  Proofs.relation_formed arity left right

theorem WeakeningStep.witness_accepted {ctx : Context} {step : WeakeningStep} {child : Level1.Appeal}
    (guard : step.sourceGuard ctx = true)
    (premise : Level1.level.Accepts ctx child step.child.formula) :
    Level1.level.Accepts ctx (step.witness child) step.target.formula :=
  Proofs.weakening_witness guard premise

theorem TransitivityStep.witness_accepted {ctx : Context} {step : TransitivityStep}
    {first second : Level1.Appeal}
    (guard : step.sourceGuard ctx = true)
    (arity : ctx.hasArity (if step.target.iffp then "IFF" else "EQUAL") 2 = true)
    (schema : relationTransitivity step.target.iffp ∈ ctx.theorems)
    (firstAccepted : Level1.level.Accepts ctx first step.first.formula)
    (secondAccepted : Level1.level.Accepts ctx second step.second.formula) :
    Level1.level.Accepts ctx (step.witness first second) step.target.formula :=
  Proofs.transitivity_witness guard arity schema firstAccepted secondAccepted

/-- A checked EqTrace relation gives the exact hypbox goal for either
constant contradiction arm. This proof does not require that the new
candidate pass a second check. -/
theorem ConstantContradiction.witness_accepted {ctx : Context} {step : ConstantContradiction}
    {relationProof : Level1.Appeal} (guard : step.sourceGuard ctx = true)
    (arity : ctx.hasArity (if step.header.iffp then "IFF" else "EQUAL") 2 = true)
    (fact : step.requiredTheorem ∈ ctx.theorems)
    (premise : Level1.level.Accepts ctx relationProof step.header.formula) :
    ∃ goal witness, step.header.box.formula = some goal ∧
      step.witness relationProof = some witness ∧ Level1.level.Accepts ctx witness goal :=
  Proofs.constant_contradiction_witness guard arity fact premise

theorem header_atbl_iff (ctx : Context) (h : TraceHeader) :
    h.atbl ctx = true ↔ h.box.atbl ctx = true ∧ termAtbl ctx h.lhs = true ∧
      termAtbl ctx h.rhs = true :=
  Proofs.header_atbl_iff ctx h

theorem mode_arity {ctx : Context} (arities : TraceArities ctx) (mode : Bool) :
    ctx.hasArity (if mode then "IFF" else "EQUAL") 2 = true :=
  Proofs.mode_arity arities mode

theorem failWitness_accepted {ctx : Context} {h : TraceHeader}
    (arity : TraceArities ctx) (wf : h.atbl ctx = true)
    (matching : LeafMethod.fail.guard h = true) (fact : relationReflexivity h.iffp ∈ ctx.theorems) :
    Level1.level.Accepts ctx (failWitness h) h.formula :=
  Proofs.fail_witness arity wf matching fact

theorem betaWitness_accepted {ctx : Context} {h : TraceHeader}
    (arity : TraceArities ctx) (wf : h.atbl ctx = true)
    (matching : LeafMethod.beta.guard h = true) (facts : conversionFact ctx h.iffp) :
    Level1.level.Accepts ctx (betaWitness h) h.formula :=
  Proofs.beta_witness arity wf matching facts

theorem ifWitness_accepted {ctx : Context} {h condition selected : TraceHeader} {branch : IfBranch}
    {test result : Level1.Appeal} (arity : TraceArities ctx) (targetWF : h.atbl ctx = true)
    (testWF : condition.atbl ctx = true) (selectedWF : selected.atbl ctx = true)
    (matching : ifMatches h branch condition selected = true) (facts : branch.facts ctx h.iffp)
    (testOK : Level1.level.Accepts ctx test condition.formula)
    (selectedOK : Level1.level.Accepts ctx result selected.formula) :
    Level1.level.Accepts ctx (ifWitness h branch condition selected test result) h.formula :=
  Proofs.if_witness arity targetWF testWF selectedWF matching facts testOK selectedOK

theorem notWitness_accepted {ctx : Context} {h child : TraceHeader} {premise : Level1.Appeal}
    (arity : TraceArities ctx) (targetWF : h.atbl ctx = true) (childWF : child.atbl ctx = true)
    (matching : notMatches h child = true) (facts : NotFacts ctx h.iffp child.rhs)
    (premiseOK : Level1.level.Accepts ctx premise child.formula) :
    Level1.level.Accepts ctx (notWitness h child premise) h.formula :=
  Proofs.not_witness arity targetWF childWF matching facts premiseOK

theorem negativeIfWitness_accepted {ctx : Context} {h : TraceHeader} {arg : Term}
    (arity : TraceArities ctx) (targetWF : h.atbl ctx = true)
    (matching : negativeIfMatches h arg = true) (facts : NegativeIfFacts ctx h.iffp) :
    Level1.level.Accepts ctx (negativeIfWitness h arg) h.formula :=
  Proofs.negative_if_witness arity targetWF matching facts

end Silmaril.Milawa.Level8
