module

public import Silmaril.Logic.Milawa.Builders.Defs
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality

public section

namespace Silmaril.Milawa.Builders.Proofs

open Level1

local infixr:55 " ⋎ " => Formula.por
local infix:65 " ≐ " => Formula.pequal

variable {ctx : Context} {p : Formula}

private theorem lengthSubstitute (args : Arguments) (sigma : Substitution) :
    (args.substitute sigma).length = args.length := by
  induction args using Arguments.rec (motive_1 := fun _ => True) with
  | var | quote | call | lambda => trivial
  | nil => rfl
  | cons _ _ _ ih => simp only [Arguments.substitute, Arguments.length, ih]

mutual
  theorem dualTerm (basis : EqualityBasis ctx) (hp : FormulaOK ctx p) (term : Term)
      {scope : String → Bool} {left right : Substitution}
      (wf : term.wellFormed ctx.hasArity scope = true)
      (bound : ∀ name, variableName name = true → scope name = true →
        Derives ctx (p ⋎ (((left.lookup name).getD (.var name)) ≐
          ((right.lookup name).getD (.var name))))) :
      Derives ctx (p ⋎ (term.substitute left ≐ term.substitute right)) := by
    cases term with
    | var name =>
      have checks : variableName name = true ∧ scope name = true :=
        Bool.and_eq_true_iff.mp wf
      exact bound name checks.1 checks.2
    | quote _ => exact expand hp (reflexivity basis rfl)
    | call name args =>
      simp only [Term.wellFormed, Bool.and_eq_true] at wf
      have arity : ctx.hasArity name (args.substitute left).length = true := by
        rw [lengthSubstitute]
        exact wf.1.2
      exact congrCall name wf.1.1 arity (dualArgs basis hp args wf.2 bound) hp
    | lambda formals body actuals =>
      simp only [Term.wellFormed, Bool.and_eq_true, beq_iff_eq] at wf
      have args := dualArgs basis hp actuals wf.2 bound
      have bodyEq := dualTerm basis hp body wf.1.2
        (fun name valid _ => zipEquated basis hp args formals name valid)
      exact congrLambdaFromBody basis wf.1.1.1.1 wf.1.1.1.2
        (wf.1.1.2.trans (lengthSubstitute actuals left).symm) wf.1.2 args bodyEq

  private theorem dualArgs (basis : EqualityBasis ctx) (hp : FormulaOK ctx p) (args : Arguments)
      {scope : String → Bool} {left right : Substitution}
      (wf : args.wellFormed ctx.hasArity scope = true)
      (bound : ∀ name, variableName name = true → scope name = true →
        Derives ctx (p ⋎ (((left.lookup name).getD (.var name)) ≐
          ((right.lookup name).getD (.var name))))) :
      EqArgs ctx p (args.substitute left) (args.substitute right) := by
    cases args with
    | nil => exact .nil
    | cons head rest =>
      simp only [Arguments.wellFormed, Bool.and_eq_true] at wf
      exact .cons (dualTerm basis hp head wf.1 bound) (dualArgs basis hp rest wf.2 bound)
end

end Silmaril.Milawa.Builders.Proofs
