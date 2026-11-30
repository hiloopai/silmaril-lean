module

public import Silmaril.Logic.Milawa.Admission.Recursive.Defs
import Silmaril.Proofs.Logic.Milawa.Admission.Extension
import Silmaril.Proofs.Logic.Milawa.Soundness

public section

namespace Silmaril.Milawa.Admission.Recursive.Proofs

variable {prior after : Interpretation} {env : Valuation} {name : String}

theorem notExact (base : prior.BaseCompatible) (valid : notEquation.Valid prior) (x : Object) :
    prior "NOT" [x] = if x = .nil then .symbol "T" else .nil := by
  have equation := valid (fun _ => x)
  change prior "NOT" [x] = prior "IF" [x, .nil, .symbol "T"] at equation
  exact equation.trans (base "IF" _ rfl x .nil (.symbol "T"))

private theorem eval_substitute_terms (prior : Interpretation) (env : Valuation)
    (formals : List String) (actuals : Arguments) (terms : List Term)
    (length : formals.length = actuals.length) (closed : terms.all (closedOver formals) = true) :
    (terms.map (Term.substitute (formals.zip actuals.toList))).map (Term.eval prior env) =
      terms.map (Term.eval prior (bindValues formals (Term.evalArgs prior env actuals))) := by
  rw [List.map_map, Silmaril.Milawa.Proofs.evalArgs_map]
  apply List.map_congr_left
  intro term member
  apply Silmaril.Milawa.Proofs.eval_substitute_zip
  · intro var free
    simpa using List.all_eq_true.mp (List.all_eq_true.mp closed term member) var free
  · exact length.trans (Silmaril.Milawa.Proofs.length_toList actuals).symm

theorem eval_substituted_call (prior : Interpretation) (env : Valuation)
    (formals : List String) (actuals : Arguments) (call : RecursiveCall)
    (length : formals.length = actuals.length) (closed : callClosedOver formals call = true) :
    let localEnv := bindValues formals (Term.evalArgs prior env actuals)
    let substituted := call.substitute (formals.zip actuals.toList)
    substituted.actuals.map (Term.eval prior env) = call.actuals.map (Term.eval prior localEnv) ∧
      substituted.rulers.map (Term.eval prior env) = call.rulers.map (Term.eval prior localEnv) := by
  simp only [callClosedOver, Bool.and_eq_true] at closed
  exact ⟨eval_substitute_terms prior env formals actuals call.actuals length closed.1,
    eval_substitute_terms prior env formals actuals call.rulers length closed.2⟩

mutual
  theorem demands_sublist (body : Body) (prior : Interpretation) (env : Valuation) :
      (body.demanded prior env).Sublist body.calls := by
    cases body with
    | stable | self => exact List.Sublist.refl _
    | call _ args | lambdaActuals _ _ args => exact actuals_demands_sublist args prior env
    | lambdaBody formals body actuals =>
      exact (demands_sublist body prior (bindValues formals (Term.evalArgs prior env actuals))).map _
    | branch test yes no =>
      simp only [Body.demanded, Body.calls]
      by_cases inactive : test.eval prior env = .nil
      · rw [ite_eq_left inactive]
        exact List.sublist_append_of_sublist_right ((demands_sublist no prior env).map _)
      · rw [ite_eq_right inactive]
        exact List.sublist_append_of_sublist_left ((demands_sublist yes prior env).map _)

  theorem actuals_demands_sublist (args : Actuals) (prior : Interpretation) (env : Valuation) :
      (args.demanded prior env).Sublist args.calls := by
    cases args with
    | nil => exact List.Sublist.refl _
    | cons head tail =>
      exact (demands_sublist head prior env).append (actuals_demands_sublist tail prior env)
end

private theorem lift_live {test : Term} {rest : List RecursiveCall}
    (live : test.eval prior env ≠ .nil)
    (ih : ∀ c ∈ rest, ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil)
    (c : RecursiveCall) (mem : c ∈ addRuler test rest) :
    ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
  obtain ⟨entry, inRest, rfl⟩ := List.mem_map.mp mem
  intro ruler inRulers
  rcases List.mem_cons.mp inRulers with rfl | inTail
  · exact live
  · exact ih entry inRest ruler inTail

private theorem lambda_body_guards {formals : List String} {inner : Body} {actuals : Arguments}
    (valid : (Body.lambdaBody formals inner actuals).valid name = true) :
    actuals.mentions name = false ∧ formals.length = actuals.length ∧
      inner.valid name = true ∧ ∀ c ∈ inner.calls, callClosedOver formals c = true := by
  simp only [Body.valid, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨stable, binder⟩, innerValid⟩, closed⟩ := valid
  have length := ((Silmaril.Milawa.Proofs.lambdaBinderValid_iff formals (inner.term name) actuals).mp
    binder).2.2.2
  exact ⟨by simpa using stable, length, innerValid, List.all_eq_true.mp closed⟩

mutual
  theorem demanded_rulers {env : Valuation} (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (body : Body) (valid : body.valid name = true) (c : RecursiveCall)
      (mem : c ∈ body.demanded prior env) : ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases body with
    | stable _ => simp [Body.demanded] at mem
    | self args =>
      simp only [Body.demanded, List.mem_singleton] at mem
      subst c
      simp
    | call _ args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact actuals_demanded_rulers notLaw args valid.2 c mem
    | lambdaActuals _ _ args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact actuals_demanded_rulers notLaw args valid.2 c mem
    | lambdaBody formals inner actuals =>
      obtain ⟨_, length, innerValid, closed⟩ := lambda_body_guards valid
      simp only [Body.demanded] at mem
      obtain ⟨original, demand, rfl⟩ := List.mem_map.mp mem
      let localEnv := bindValues formals (Term.evalArgs prior env actuals)
      have close := closed original ((demands_sublist inner prior localEnv).mem demand)
      have eq := (eval_substituted_call prior env formals actuals original length close).2
      intro ruler inRulers
      have valueMem := List.mem_map_of_mem (f := Term.eval prior env) inRulers
      rw [eq] at valueMem
      obtain ⟨localRuler, inOriginal, same⟩ := List.mem_map.mp valueMem
      rw [← same]
      exact demanded_rulers (env := localEnv) notLaw inner innerValid original demand localRuler inOriginal
    | branch test yes no =>
      simp only [Body.demanded] at mem
      simp only [Body.valid, Bool.and_eq_true] at valid
      by_cases inactive : test.eval prior env = .nil
      · rw [ite_eq_left inactive] at mem
        have live : (negate test).eval prior env ≠ .nil := by
          simp [negate, Term.eval, Term.evalArgs, notLaw, inactive, Object.nil]
        exact lift_live live (fun entry reached =>
          demanded_rulers notLaw no valid.2 entry reached) c mem
      · rw [ite_eq_right inactive] at mem
        exact lift_live inactive (fun entry reached =>
          demanded_rulers notLaw yes valid.1.2 entry reached) c mem

  theorem actuals_demanded_rulers {env : Valuation}
      (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (args : Actuals) (valid : args.valid name = true) (c : RecursiveCall)
      (mem : c ∈ args.demanded prior env) : ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases args with
    | nil => simp [Actuals.demanded] at mem
    | cons head tail =>
      simp only [Actuals.valid, Bool.and_eq_true] at valid
      simp only [Actuals.demanded, List.mem_append] at mem
      rcases mem with inHead | inTail
      · exact demanded_rulers notLaw head valid.1 c inHead
      · exact actuals_demanded_rulers notLaw tail valid.2 c inTail
end

private theorem mem_addRuler (test : Term) {c : RecursiveCall} {cs : List RecursiveCall}
    (mem : c ∈ cs) : { c with rulers := test :: c.rulers } ∈ addRuler test cs :=
  List.mem_map_of_mem mem

variable {f g : List Object → Object}

mutual
  theorem eval_congr {env : Valuation} (body : Body) (valid : body.valid name = true)
      (agree : ∀ c ∈ body.demanded prior env,
        f (c.actuals.map (Term.eval prior env)) = g (c.actuals.map (Term.eval prior env))) :
      body.eval prior env f = body.eval prior env g := by
    cases body with
    | stable _ => rfl
    | self args =>
      simp only [Body.eval, Silmaril.Milawa.Proofs.evalArgs_map]
      exact agree ⟨args.toList, []⟩ (by simp [Body.demanded])
    | call target args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact congrArg (prior target) (actuals_eval_congr args valid.2 agree)
    | lambdaActuals formals inner args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact congrArg (fun values => inner.eval prior (bindValues formals values))
        (actuals_eval_congr args valid.2 agree)
    | lambdaBody formals inner actuals =>
      obtain ⟨_, length, innerValid, closed⟩ := lambda_body_guards valid
      simp only [Body.eval]
      apply eval_congr (env := bindValues formals (Term.evalArgs prior env actuals)) inner innerValid
      intro c mem
      let localEnv := bindValues formals (Term.evalArgs prior env actuals)
      have close := closed c ((demands_sublist inner prior localEnv).mem mem)
      have eq := (eval_substituted_call prior env formals actuals c length close).1
      rw [← eq]
      exact agree _ (List.mem_map_of_mem mem)
    | branch test yes no =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      by_cases inactive : test.eval prior env = .nil
      · simp only [Body.eval, ite_eq_left inactive]
        apply eval_congr no valid.2
        intro c mem
        exact agree { c with rulers := negate test :: c.rulers } (by
          simpa only [Body.demanded, ite_eq_left inactive] using mem_addRuler (negate test) mem)
      · simp only [Body.eval, ite_eq_right inactive]
        apply eval_congr yes valid.1.2
        intro c mem
        exact agree { c with rulers := test :: c.rulers } (by
          simpa only [Body.demanded, ite_eq_right inactive] using mem_addRuler test mem)

  theorem actuals_eval_congr {env : Valuation} (args : Actuals) (valid : args.valid name = true)
      (agree : ∀ c ∈ args.demanded prior env,
        f (c.actuals.map (Term.eval prior env)) = g (c.actuals.map (Term.eval prior env))) :
      args.eval prior env f = args.eval prior env g := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Actuals.valid, Bool.and_eq_true] at valid
      simp only [Actuals.eval]
      rw [eval_congr head valid.1 (fun c mem => agree c (List.mem_append_left _ mem)),
        actuals_eval_congr tail valid.2 (fun c mem => agree c (List.mem_append_right _ mem))]
end

mutual
  theorem eval_term {env : Valuation} (base : prior.BaseCompatible)
      (keep : ∀ target, target ≠ name → ∀ values, after target values = prior target values)
      (body : Body) (valid : body.valid name = true) :
      body.eval prior env (after name) = (body.term name).eval after env := by
    cases body with
    | stable term =>
      exact (Admission.Proofs.eval_agrees keep env term (by simpa [Body.valid] using valid)).symm
    | self args =>
      simp only [Body.eval, Body.term, Term.eval]
      rw [Admission.Proofs.evalArgs_agrees keep env args (by simpa [Body.valid] using valid)]
    | call target args =>
      simp only [Body.valid, Bool.and_eq_true, bne_iff_ne] at valid
      simp only [Body.eval, Body.term, Term.eval, keep target valid.1,
        actuals_eval_term base keep args valid.2]
    | lambdaBody formals inner actuals =>
      obtain ⟨stable, _, innerValid, _⟩ := lambda_body_guards valid
      simp only [Body.eval, Body.term, Term.eval, Admission.Proofs.evalArgs_agrees keep env actuals stable]
      exact eval_term (env := bindValues formals (Term.evalArgs prior env actuals)) base keep inner innerValid
    | lambdaActuals formals inner actuals =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      simp only [Body.eval, Body.term, Term.eval, actuals_eval_term base keep actuals valid.2]
      exact (Admission.Proofs.eval_agrees keep _ inner (by simpa using valid.1.1)).symm
    | branch test yes no =>
      simp only [Body.valid, Bool.and_eq_true, bne_iff_ne] at valid
      obtain ⟨⟨⟨notIf, testStable⟩, yesValid⟩, noValid⟩ := valid
      have testEq := Admission.Proofs.eval_agrees keep env test (by simpa using testStable)
      simp only [Body.eval, Body.term, Arguments.ofList, Term.eval, Term.evalArgs, testEq,
        keep "IF" (Ne.symm notIf), base "IF" _ rfl, eval_term base keep yes yesValid,
        eval_term base keep no noValid]

  theorem actuals_eval_term {env : Valuation} (base : prior.BaseCompatible)
      (keep : ∀ target, target ≠ name → ∀ values, after target values = prior target values)
      (args : Actuals) (valid : args.valid name = true) :
      args.eval prior env (after name) = Term.evalArgs after env (args.terms name) := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Actuals.valid, Bool.and_eq_true] at valid
      simp only [Actuals.eval, Actuals.terms, Term.evalArgs,
        eval_term base keep head valid.1, actuals_eval_term base keep tail valid.2]
end

end Silmaril.Milawa.Admission.Recursive.Proofs
