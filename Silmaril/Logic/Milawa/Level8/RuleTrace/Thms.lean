module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Match.Thms
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.RuleTrace

public section

namespace Silmaril.Milawa.Level8.RuleTrace

theorem Application.fieldsOk_iff (app : Application) : app.fieldsOk = true ↔ app.Fields :=
  Proofs.fieldsOk_iff app

theorem Application.environmentOk_iff (app : Application) (ctx : Context) :
    app.environmentOk ctx = true ↔ app.Environment ctx :=
  Proofs.environmentOk_iff app ctx

theorem Application.sourceGuard_iff (app : Application) (ctx : Context) :
    app.sourceGuard ctx = true ↔ app.Fields ∧ app.Environment ctx ∧ app.target.atbl ctx = true := by
  simp [Application.sourceGuard, app.fieldsOk_iff, app.environmentOk_iff, Bool.and_eq_true, and_assoc]

theorem Application.unconditionalGuard_iff (app : Application) (ctx : Context) :
    app.unconditionalGuard ctx = true ↔
      app.sourceGuard ctx = true ∧ app.rule.hyps = [] := by
  simp [Application.unconditionalGuard, Bool.and_eq_true]

theorem Application.outputGuard_iff (app : Application) (ctx : Context) :
    app.outputGuard ctx = true ↔ app.OutputFacts ctx := by
  cases h : app.needsIff <;> simp [Application.outputGuard, Application.OutputFacts, h, Bool.and_eq_true]

theorem Application.instantiatedClause_eq {app : Application} (fields : app.Fields) :
    app.rule.formula.substitute app.sigma = app.instantiatedClause :=
  Proofs.instantiatedClause_eq fields

theorem not_atbl {ctx : Context} {arg : Term} (arity : ctx.hasArity "NOT" 1 = true)
    (wf : termAtbl ctx arg = true) : termAtbl ctx (notTerm arg) = true :=
  Proofs.not_atbl arity wf

theorem Application.instance_accepted {ctx : Context} {app : Application}
    (fields : app.Fields) (env : app.Environment ctx) (target : app.target.atbl ctx = true)
    (notArity : app.rule.hyps ≠ [] → ctx.hasArity "NOT" 1 = true)
    (hyps : ∀ term ∈ app.hypotheses, termAtbl ctx term = true) :
    Level1.level.Accepts ctx (Inference.theoremInstance app.rule.formula app.sigma) app.instantiatedClause :=
  Proofs.application_instance fields env target notArity hyps

theorem Application.finish_accepted {ctx : Context} {app : Application} {proof : Level1.Appeal}
    (fields : app.Fields) (env : app.Environment ctx) (target : app.target.atbl ctx = true)
    (facts : app.OutputFacts ctx)
    (given : Level1.level.Accepts ctx proof (under app.target.box.formula app.nonNilClaim)) :
    Level1.level.Accepts ctx (app.finish proof) app.target.formula :=
  Proofs.finish_accepted fields env target facts given

theorem Application.unconditional_accepted {ctx : Context} {app : Application}
    (guard : app.unconditionalGuard ctx = true) (facts : app.OutputFacts ctx) :
    Level1.level.Accepts ctx app.compileUnconditional app.target.formula :=
  Proofs.unconditional_accepted guard facts

end Silmaril.Milawa.Level8.RuleTrace
