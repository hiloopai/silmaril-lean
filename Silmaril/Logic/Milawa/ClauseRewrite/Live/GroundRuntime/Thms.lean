module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Defs
import Silmaril.Proofs.Logic.Milawa.ClauseRewrite.Live.GroundRuntime

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime

open Level8.Ground (Evaluation EvaluatedArguments termAtArity initialArities
  definitionGuard bindValues ifApplication)

/-- A value and its evaluation from the landed evaluator survive unchanged. -/
theorem attempt_of_run {ctx : Context} {depth : Nat} {term : Term} {value : Object}
    {evaluation : Evaluation ctx term value}
    (run : Evaluation.run ctx depth term = some ⟨value, evaluation⟩) :
    attempt ctx depth term = some (some value) :=
  Proofs.attempt_of_run run

/-- Erasing the distinction between hard error and miss recovers the landed
evaluator's value projection. -/
theorem attempt_join (ctx : Context) (depth : Nat) (term : Term) :
    (attempt ctx depth term).join = (Evaluation.run ctx depth term).map Sigma.fst :=
  Proofs.attempt_join ctx depth term

/-- Project eager argument evaluation to the landed ordered values. -/
theorem attemptArgs_join (ctx : Context) (depth : Nat) (args : Arguments) :
    (attemptArgs ctx depth args).join = (EvaluatedArguments.run ctx depth args).map Sigma.fst :=
  Proofs.attemptArgs_join ctx depth args

/-- An ordinary call evaluates its arguments before dispatch. A reached
overflow aborts. A nonprimitive call checks the first matching definition
and evaluates its substituted body at decremented depth. -/
theorem attempt_call (ctx : Context) (depth : Nat) (name : String) (args : Arguments)
    (ordinary : name ≠ "IF") (formed : termAtArity ctx (.call name args) = true) :
    attempt ctx (depth + 1) (.call name args) =
      (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) fun values =>
      match initialArities.lookup name with
      | some arity =>
        if arity == values.length then
          if addOverflows name values then none else some (Level1.baseEval name values)
        else some none
      | none =>
        match ctx.definitions.find? (fun entry => entry.name == name) with
        | none => some none
        | some defn =>
          if defn.formals.length == values.length && definitionGuard ctx defn then
            attempt ctx depth (defn.body.substitute (bindValues defn.formals values))
          else some none :=
  Proofs.attempt_call ctx depth name args ordinary formed

/-- A successful IF test selects exactly one arm. A test miss or abort
returns its corresponding outcome without evaluating an arm. -/
theorem attempt_if (ctx : Context) (depth : Nat) (test yes no : Term)
    (formed : termAtArity ctx (ifApplication test yes no) = true) :
    attempt ctx (depth + 1) (ifApplication test yes no) =
      (attempt ctx (depth + 1) test).bind fun result => result.elim (some none) fun value =>
        if value == .nil then attempt ctx (depth + 1) no else attempt ctx (depth + 1) yes :=
  Proofs.attempt_if ctx depth test yes no formed

/-- A lambda evaluates its actuals eagerly, then evaluates its substituted
body at decremented depth. -/
theorem attempt_lambda (ctx : Context) (depth : Nat) (formals : List String) (body : Term)
    (args : Arguments) (formed : termAtArity ctx (.lambda formals body args) = true) :
    attempt ctx (depth + 1) (.lambda formals body args) =
      (attemptArgs ctx (depth + 1) args).bind fun result => result.elim (some none) fun values =>
        attempt ctx depth (body.substitute (bindValues formals values)) :=
  Proofs.attempt_lambda ctx depth formals body args formed

/-- Addition on two evaluated typed objects uses the source NFIX operands
and fails hard at the 30-bit bound. -/
theorem attempt_add {ctx : Context} {depth : Nat} {args : Arguments} {left right : Object}
    (formed : termAtArity ctx (.call "+" args) = true)
    (values : attemptArgs ctx (depth + 1) args = some (some [left, right])) :
    attempt ctx (depth + 1) (.call "+" args) =
      if left.natFix + right.natFix < 1073741824 then some (some (.nat (left.natFix + right.natFix)))
      else none :=
  Proofs.attempt_add formed values

end Silmaril.Milawa.ClauseRewrite.Live.GroundRuntime
