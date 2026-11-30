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

private theorem lift_rulers {test : Term} {rest calls : List RecursiveCall}
    (live : test.eval prior env ≠ .nil)
    (ih : ∀ c ∈ rest, c ∈ calls ∧ ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil)
    (c : RecursiveCall) (mem : c ∈ addRuler test rest) :
    c ∈ addRuler test calls ∧ ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
  obtain ⟨entry, inRest, rfl⟩ := List.mem_map.mp mem
  obtain ⟨inCalls, rulers⟩ := ih entry inRest
  refine ⟨List.mem_map_of_mem inCalls, ?_⟩
  intro ruler inRulers
  rcases List.mem_cons.mp inRulers with rfl | inTail
  · exact live
  · exact rulers ruler inTail

mutual
  theorem demanded_sound (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (body : Body) (c : RecursiveCall) (mem : c ∈ body.demanded prior env) :
      c ∈ body.calls ∧ ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases body with
    | stable _ => simp [Body.demanded] at mem
    | self args =>
      simp only [Body.demanded, List.mem_singleton] at mem
      subst c
      simp [Body.calls]
    | call _ args => exact actuals_demanded_sound notLaw args c mem
    | branch test yes no =>
      simp only [Body.demanded] at mem
      by_cases inactive : test.eval prior env = .nil
      · rw [ite_eq_left inactive] at mem
        have live : (negate test).eval prior env ≠ .nil := by
          simp [negate, Term.eval, Term.evalArgs, notLaw, inactive, Object.nil]
        obtain ⟨source, active⟩ := lift_rulers live
          (fun entry reached => demanded_sound notLaw no entry reached) c mem
        exact ⟨List.mem_append_right _ source, active⟩
      · rw [ite_eq_right inactive] at mem
        obtain ⟨source, active⟩ := lift_rulers inactive
          (fun entry reached => demanded_sound notLaw yes entry reached) c mem
        exact ⟨List.mem_append_left _ source, active⟩

  theorem actuals_demanded_sound
      (notLaw : ∀ x, prior "NOT" [x] = if x = .nil then .symbol "T" else .nil)
      (args : Actuals) (c : RecursiveCall) (mem : c ∈ args.demanded prior env) :
      c ∈ args.calls ∧ ∀ ruler ∈ c.rulers, ruler.eval prior env ≠ .nil := by
    cases args with
    | nil => simp [Actuals.demanded] at mem
    | cons head tail =>
      simp only [Actuals.demanded, List.mem_append] at mem
      rcases mem with inHead | inTail
      · obtain ⟨source, active⟩ := demanded_sound notLaw head c inHead
        exact ⟨List.mem_append_left _ source, active⟩
      · obtain ⟨source, active⟩ := actuals_demanded_sound notLaw tail c inTail
        exact ⟨List.mem_append_right _ source, active⟩
end

private theorem mem_addRuler (test : Term) {c : RecursiveCall} {cs : List RecursiveCall}
    (mem : c ∈ cs) : { c with rulers := test :: c.rulers } ∈ addRuler test cs :=
  List.mem_map_of_mem mem

variable {f g : List Object → Object}

mutual
  theorem eval_congr (body : Body)
      (agree : ∀ c ∈ body.demanded prior env,
        f (c.actuals.map (Term.eval prior env)) = g (c.actuals.map (Term.eval prior env))) :
      body.eval prior env f = body.eval prior env g := by
    cases body with
    | stable _ => rfl
    | self args =>
      simp only [Body.eval, Silmaril.Milawa.Proofs.evalArgs_map]
      exact agree ⟨args.toList, []⟩ (by simp [Body.demanded])
    | call target args =>
      exact congrArg (prior target) (actuals_eval_congr args agree)
    | branch test yes no =>
      by_cases inactive : test.eval prior env = .nil
      · simp only [Body.eval, ite_eq_left inactive]
        apply eval_congr no
        intro c mem
        exact agree { c with rulers := negate test :: c.rulers } (by
          simpa only [Body.demanded, ite_eq_left inactive] using mem_addRuler (negate test) mem)
      · simp only [Body.eval, ite_eq_right inactive]
        apply eval_congr yes
        intro c mem
        exact agree { c with rulers := test :: c.rulers } (by
          simpa only [Body.demanded, ite_eq_right inactive] using mem_addRuler test mem)

  theorem actuals_eval_congr (args : Actuals)
      (agree : ∀ c ∈ args.demanded prior env,
        f (c.actuals.map (Term.eval prior env)) = g (c.actuals.map (Term.eval prior env))) :
      args.eval prior env f = args.eval prior env g := by
    cases args with
    | nil => rfl
    | cons head tail =>
      simp only [Actuals.eval]
      rw [eval_congr head (fun c mem => agree c (List.mem_append_left _ mem)),
        actuals_eval_congr tail (fun c mem => agree c (List.mem_append_right _ mem))]
end

mutual
  theorem eval_term (base : prior.BaseCompatible)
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
    | branch test yes no =>
      simp only [Body.valid, Bool.and_eq_true, bne_iff_ne] at valid
      obtain ⟨⟨⟨notIf, testStable⟩, yesValid⟩, noValid⟩ := valid
      have testEq := Admission.Proofs.eval_agrees keep env test (by simpa using testStable)
      simp only [Body.eval, Body.term, Arguments.ofList, Term.eval, Term.evalArgs, testEq,
        keep "IF" (Ne.symm notIf), base "IF" _ rfl, eval_term base keep yes yesValid,
        eval_term base keep no noValid]

  theorem actuals_eval_term (base : prior.BaseCompatible)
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
