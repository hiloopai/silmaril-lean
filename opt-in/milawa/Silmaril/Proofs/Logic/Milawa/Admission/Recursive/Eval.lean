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
  theorem demands_sublist (body : Body) (name : String) (interpret : Interpretation) (env : Valuation) :
      (body.demanded name interpret env).Sublist (body.calls name) := by
    cases body with
    | stable => exact List.Sublist.refl _
    | self args => exact (actuals_demands_sublist args name interpret env).cons_cons _
    | call _ args => exact actuals_demands_sublist args name interpret env
    | lambdaApp formals body args =>
      exact (actuals_demands_sublist args name interpret env).append
        ((demands_sublist body name interpret
          (bindValues formals (Term.evalArgs interpret env (args.terms name)))).map _)
    | branch test yes no =>
      simp only [Body.demanded, Body.calls]
      apply (demands_sublist test name interpret env).append
      by_cases inactive : (test.term name).eval interpret env = .nil
      · rw [ite_eq_left inactive]
        exact List.sublist_append_of_sublist_right ((demands_sublist no name interpret env).map _)
      · rw [ite_eq_right inactive]
        exact List.sublist_append_of_sublist_left ((demands_sublist yes name interpret env).map _)

  theorem actuals_demands_sublist (args : Actuals) (name : String) (interpret : Interpretation)
      (env : Valuation) : (args.demanded name interpret env).Sublist (args.calls name) := by
    cases args with
    | nil => exact List.Sublist.refl _
    | cons head tail =>
      exact (demands_sublist head name interpret env).append (actuals_demands_sublist tail name interpret env)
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

private theorem lambda_guards {formals : List String} {inner : Body} {actuals : Actuals}
    (valid : (Body.lambdaApp formals inner actuals).valid name = true) :
    formals.length = (actuals.terms name).length ∧ actuals.valid name = true ∧
      inner.valid name = true ∧ ∀ c ∈ inner.calls name, callClosedOver formals c = true := by
  simp only [Body.valid, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨binder, actualsValid⟩, innerValid⟩, closed⟩ := valid
  have length := ((Silmaril.Milawa.Proofs.lambdaBinderValid_iff formals (inner.term name)
    (actuals.terms name)).mp binder).2.2.2
  exact ⟨length, actualsValid, innerValid, List.all_eq_true.mp closed⟩

mutual
  theorem demanded_rulers {env : Valuation}
      (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (body : Body) (valid : body.valid name = true) (c : RecursiveCall)
      (mem : c ∈ body.demanded name prior env) : ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases body with
    | stable _ => simp [Body.demanded] at mem
    | self args =>
      rcases List.mem_cons.mp mem with rfl | inArgs
      · simp
      · exact actuals_demanded_rulers notLaw args valid c inArgs
    | call _ args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact actuals_demanded_rulers notLaw args valid.2 c mem
    | lambdaApp formals inner actuals =>
      obtain ⟨length, actualsValid, innerValid, closed⟩ := lambda_guards valid
      simp only [Body.demanded, List.mem_append] at mem
      rcases mem with inActuals | inBody
      · exact actuals_demanded_rulers notLaw actuals actualsValid c inActuals
      · obtain ⟨original, demand, rfl⟩ := List.mem_map.mp inBody
        let terms := actuals.terms name
        let localEnv := bindValues formals (Term.evalArgs prior env terms)
        have close := closed original ((demands_sublist inner name prior localEnv).mem demand)
        have eq := (eval_substituted_call prior env formals terms original length close).2
        intro ruler inRulers
        have valueMem := List.mem_map_of_mem (f := Term.eval prior env) inRulers
        rw [eq] at valueMem
        obtain ⟨localRuler, inOriginal, same⟩ := List.mem_map.mp valueMem
        rw [← same]
        exact demanded_rulers (env := localEnv) notLaw inner innerValid original demand localRuler inOriginal
    | branch test yes no =>
      simp only [Body.demanded, List.mem_append] at mem
      simp only [Body.valid, Bool.and_eq_true] at valid
      rcases mem with inTest | inBranch
      · exact demanded_rulers notLaw test valid.1.1.2 c inTest
      · by_cases inactive : (test.term name).eval prior env = .nil
        · rw [ite_eq_left inactive] at inBranch
          have live : (negate (test.term name)).eval prior env ≠ .nil := by
            simp [negate, Term.eval, Term.evalArgs, notLaw, inactive, Object.nil]
          exact lift_live live (fun entry reached =>
            demanded_rulers notLaw no valid.2 entry reached) c inBranch
        · rw [ite_eq_right inactive] at inBranch
          exact lift_live inactive (fun entry reached =>
            demanded_rulers notLaw yes valid.1.2 entry reached) c inBranch

  theorem actuals_demanded_rulers {env : Valuation}
      (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (args : Actuals) (valid : args.valid name = true) (c : RecursiveCall)
      (mem : c ∈ args.demanded name prior env) : ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases args with
    | nil => simp [Actuals.demanded] at mem
    | cons head tail =>
      simp only [Actuals.valid, Bool.and_eq_true] at valid
      simp only [Actuals.demanded, List.mem_append] at mem
      rcases mem with inHead | inTail
      · exact demanded_rulers notLaw head valid.1 c inHead
      · exact actuals_demanded_rulers notLaw tail valid.2 c inTail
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
      simp only [Body.eval, Body.term, Term.eval, actuals_eval_term base keep args valid]
    | call target args =>
      simp only [Body.valid, Bool.and_eq_true, bne_iff_ne] at valid
      simp only [Body.eval, Body.term, Term.eval, keep target valid.1,
        actuals_eval_term base keep args valid.2]
    | lambdaApp formals inner actuals =>
      obtain ⟨_, actualsValid, innerValid, _⟩ := lambda_guards valid
      simp only [Body.eval, Body.term, Term.eval, actuals_eval_term base keep actuals actualsValid]
      exact eval_term (env := bindValues formals (Term.evalArgs after env (actuals.terms name)))
        base keep inner innerValid
    | branch test yes no =>
      simp only [Body.valid, Bool.and_eq_true, bne_iff_ne] at valid
      obtain ⟨⟨⟨notIf, testValid⟩, yesValid⟩, noValid⟩ := valid
      simp only [Body.eval, Body.term, Arguments.ofList, Term.eval, Term.evalArgs,
        keep "IF" (Ne.symm notIf), base "IF" _ rfl, eval_term base keep test testValid,
        eval_term base keep yes yesValid, eval_term base keep no noValid]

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

private theorem mem_addRuler (test : Term) {c : RecursiveCall} {cs : List RecursiveCall}
    (mem : c ∈ cs) : { c with rulers := test :: c.rulers } ∈ addRuler test cs :=
  List.mem_map_of_mem mem

variable {g : List Object → Object}

mutual
  theorem eval_congr {env : Valuation} (base : prior.BaseCompatible)
      (keep : ∀ target, target ≠ name → ∀ values, after target values = prior target values)
      (body : Body) (valid : body.valid name = true)
      (agree : ∀ c ∈ body.demanded name after env,
        after name (c.actuals.map (Term.eval after env)) = g (c.actuals.map (Term.eval after env))) :
      body.eval prior env (after name) = body.eval prior env g := by
    cases body with
    | stable _ => rfl
    | self args =>
      have argsSame := actuals_eval_congr base keep args valid
        (fun c mem => agree c (List.mem_cons_of_mem _ mem))
      simp only [Body.eval, ← argsSame, actuals_eval_term base keep args valid,
        Silmaril.Milawa.Proofs.evalArgs_map]
      exact agree ⟨(args.terms name).toList, []⟩ List.mem_cons_self
    | call target args =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      exact congrArg (prior target) (actuals_eval_congr base keep args valid.2 agree)
    | lambdaApp formals inner actuals =>
      obtain ⟨length, actualsValid, innerValid, closed⟩ := lambda_guards valid
      have argsSame := actuals_eval_congr base keep actuals actualsValid
        (fun c mem => agree c (List.mem_append_left _ mem))
      simp only [Body.eval, ← argsSame, actuals_eval_term base keep actuals actualsValid]
      let terms := actuals.terms name
      let localEnv := bindValues formals (Term.evalArgs after env terms)
      apply eval_congr (env := localEnv) base keep inner innerValid
      intro c mem
      have close := closed c ((demands_sublist inner name after localEnv).mem mem)
      have eq := (eval_substituted_call after env formals terms c length close).1
      rw [← eq]
      exact agree _ (List.mem_append_right _ (List.mem_map_of_mem mem))
    | branch test yes no =>
      simp only [Body.valid, Bool.and_eq_true] at valid
      have testSame := eval_congr base keep test valid.1.1.2
        (fun c mem => agree c (List.mem_append_left _ mem))
      simp only [Body.eval, ← testSame, eval_term base keep test valid.1.1.2]
      by_cases inactive : (test.term name).eval after env = .nil
      · simp only [ite_eq_left inactive]
        apply eval_congr base keep no valid.2
        intro c mem
        exact agree { c with rulers := negate (test.term name) :: c.rulers }
          (List.mem_append_right _ (by
            simpa only [ite_eq_left inactive] using mem_addRuler (negate (test.term name)) mem))
      · simp only [ite_eq_right inactive]
        apply eval_congr base keep yes valid.1.2
        intro c mem
        exact agree { c with rulers := test.term name :: c.rulers }
          (List.mem_append_right _ (by
            simpa only [ite_eq_right inactive] using mem_addRuler (test.term name) mem))

  theorem actuals_eval_congr {env : Valuation} (base : prior.BaseCompatible)
      (keep : ∀ target, target ≠ name → ∀ values, after target values = prior target values)
      (args : Actuals) (valid : args.valid name = true)
      (agree : ∀ c ∈ args.demanded name after env,
        after name (c.actuals.map (Term.eval after env)) = g (c.actuals.map (Term.eval after env))) :
      args.eval prior env (after name) = args.eval prior env g := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Actuals.valid, Bool.and_eq_true] at valid
      simp only [Actuals.eval]
      rw [eval_congr base keep head valid.1 (fun c mem => agree c (List.mem_append_left _ mem)),
        actuals_eval_congr base keep tail valid.2 (fun c mem => agree c (List.mem_append_right _ mem))]
end

end Silmaril.Milawa.Admission.Recursive.Proofs
