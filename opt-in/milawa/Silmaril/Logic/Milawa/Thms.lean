module

public import Silmaril.Logic.Milawa.Defs
import Silmaril.Proofs.Logic.Milawa.Soundness

public section

namespace Silmaril.Milawa

/-- A lambda's local guard checks variable names, distinctness, closure and actual count. -/
theorem lambdaBinderValid_iff (formals : List String) (body : Term) (actuals : Arguments) :
    lambdaBinderValid formals body actuals = true ↔
      (∀ name ∈ formals, variableName name = true) ∧ formals.Nodup ∧
        (∀ name ∈ body.freeVars, name ∈ formals) ∧ formals.length = actuals.length :=
  Proofs.lambdaBinderValid_iff formals body actuals

/-- Evaluate simultaneous substitution using the values of replacements in the caller. -/
theorem Term.eval_substitute (interpret : Interpretation) (env : Valuation)
    (sigma : Substitution) (term : Term) :
    (term.substitute sigma).eval interpret env =
      term.eval interpret (fun name => ((sigma.lookup name).getD (.var name)).eval interpret env) :=
  Proofs.eval_substitute interpret env sigma term

/-- Milawa beta reduction agrees with evaluation of a guarded lambda in its local valuation. -/
theorem Term.eval_beta (interpret : Interpretation) (env : Valuation)
    {formals : List String} {body : Term} {actuals : Arguments}
    (binder : lambdaBinderValid formals body actuals = true) :
    (Term.lambdaApp formals body actuals).eval interpret env =
      (body.substitute (formals.zip actuals.toList)).eval interpret env :=
  Proofs.eval_beta interpret env binder

theorem BaseFunction.eval_isSome_iff (primitive : BaseFunction) (args : List Object) :
    (primitive.eval args).isSome = true ↔ args.length = primitive.arity :=
  Proofs.baseFunction_eval_isSome primitive args

theorem baseInterpretation_compatible (fallback : Interpretation) :
    (baseInterpretation fallback).BaseCompatible :=
  Proofs.baseInterpretation_compatible fallback

/-- The base evaluator's domain is precisely the whitelist and its immediate quoted arguments
at the primitive arity. The appeal checker also applies the active context's arity table. -/
theorem baseValue_isSome_iff (name : String) (args : Arguments) :
    (baseValue name args).isSome = true ↔
      ∃ primitive values, baseFunctions.lookup name = some primitive ∧
        args.quotedValues = some values ∧ values.length = primitive.arity :=
  Proofs.baseValue_isSome name args

/-- A computed primitive value agrees with term evaluation in every compatible interpretation. -/
theorem baseValue_sound {interpret : Interpretation} (compatible : interpret.BaseCompatible)
    (env : Valuation) {name : String} {args : Arguments} {value : Object}
    (computed : baseValue name args = some value) : (Term.call name args).eval interpret env = value :=
  Proofs.baseValue_sound compatible env computed

/-- The functional equality schema holds for arbitrary function assignments. -/
theorem Formula.functionalEquality_valid (interpret : Interpretation) {formula : Formula}
    (checked : formula.functionalEquality [] [] = true) : formula.Valid interpret :=
  Proofs.functionalEquality_valid interpret checked

/-- The checker establishes validity under its input theory and, when enabled, the primitive semantics. -/
theorem Appeal.check_sound {interpret : Interpretation} {ctx : Context} {appeal : Appeal}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (accepted : appeal.check ctx = true) :
    appeal.conclusion.Valid interpret :=
  Proofs.check_sound valid compatible appeal accepted

/-- VERIFY establishes the announced statement and preserves validity of the theorem context. -/
theorem VerifyEvent.apply_sound {interpret : Interpretation} {ctx next : Context} {event : VerifyEvent}
    (valid : ctx.Valid interpret) (compatible : ctx.baseEval = true → interpret.BaseCompatible)
    (accepted : event.apply ctx = some next) :
    event.statement.Valid interpret ∧ next.Valid interpret :=
  Proofs.verify_sound valid compatible accepted

/-- The three source axioms used by the replay hold in the object semantics. -/
theorem prefixContext_valid (interpret : Interpretation) : prefixContext.Valid interpret :=
  Proofs.prefixContext_valid interpret

end Silmaril.Milawa
