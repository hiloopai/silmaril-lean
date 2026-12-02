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

end Silmaril.Milawa.Level8
