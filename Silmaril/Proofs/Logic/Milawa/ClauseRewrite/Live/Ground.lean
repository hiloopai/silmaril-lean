module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs
import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Thms

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

open Level8 (binary)
open Level8.Ground

theorem tryGround_attempt {ctrl : Control} (box : Level8.Hypbox) (term : Term) (iffp : Bool)
    (unquoted : ∀ value, term ≠ .quote value)
    (depth : 0 < ctrl.world.depth) (enabled : noexec ctrl term = false)
    (spine : definitionSpine ctrl.world ctrl.ctx = true) (defs : definitionsGuard ctrl.ctx = true)
    (closed : term.wellFormed ctrl.ctx.hasArity (fun _ => false) = true) :
    tryGround ctrl box term iffp =
      (GroundRuntime.attempt ctrl.ctx ctrl.world.depth term).map fun value =>
        value.bind fun value =>
          let rhs := resultTerm iffp value
          if rhs == term then none else some (.ground ⟨box, term, rhs, iffp⟩ ctrl.world.depth) := by
  have depthNonzero : (ctrl.world.depth == 0) = false :=
    Bool.eq_false_iff.mpr (Nat.ne_of_gt depth ∘ eq_of_beq)
  cases term with
  | quote value => exact (unquoted value rfl).elim
  | var name => simp [Term.wellFormed] at closed
  | call | lambda =>
    simp only [tryGround, depthNonzero, enabled, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      spine, defs, closed, Bool.and_self, Option.bind_eq_bind]
    cases GroundRuntime.attempt ctrl.ctx ctrl.world.depth _ <;> rfl

theorem relieveHyp_ground_abort {ctrl : Control} {assms : Assumptions} {rlimit blimit : Nat}
    {stack : List Ancestor} {rule : Rule} {hyp : Hypothesis} {goal : Term} {cache : Cache}
    (noDecision : ∀ trace, cache.lookup goal true = some trace →
      trace.header.rhs ≠ Level8.truthTerm ∧ trace.header.rhs ≠ Level8.nilTerm)
    (ground : goal.wellFormed (fun _ _ => true) (fun _ => false) = true)
    (aborted : tryGround ctrl assms.box goal true = none) :
    relieveHyp ctrl assms rlimit blimit stack rule hyp goal cache = none := by
  rw [relieveHyp.eq_def]
  cases cached : cache.lookup goal true with
  | none => simp [ground, aborted]
  | some trace =>
    obtain ⟨nontrue, nonnil⟩ := noDecision trace cached
    simp [nontrue, nonnil, ground, aborted]

private theorem eval_quoted_add (ctx : Context) (depth a b : Nat)
    (defs : definitionsGuard ctx = true) (arity : ctx.hasArity "+" 2 = true) :
    eval ctx (depth + 1) (binary "+" (.quote (.nat a)) (.quote (.nat b))) =
      if a + b < 1073741824 then some (.nat (a + b)) else none := by
  have ground :
      (binary "+" (.quote (.nat a)) (.quote (.nat b))).wellFormed ctx.hasArity (fun _ => false) = true := by
    simpa [binary, Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName] using arity
  have atArity : termAtArity ctx (binary "+" (.quote (.nat a)) (.quote (.nat b))) = true := by
    simpa [termAtArity, binary, Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName] using arity
  let args := Arguments.cons (.quote (.nat a)) (.cons (.quote (.nat b)) .nil)
  have formed : termAtArity ctx (.call "+" args) = true := atArity
  have runCall : Evaluation.run ctx (depth + 1) (.call "+" args) =
      (do
        let ⟨values, proof⟩ ← EvaluatedArguments.run ctx (depth + 1) args
        if (2 == values.length) = true then
          match computed : Level1.baseEval "+" values with
          | some value => some ⟨value, .primitive formed proof computed⟩
          | none => none
        else none) := by
    rw [Evaluation.run.eq_def]
    exact dite_eq_left formed
  have runQuoted (n : Nat) :
      Evaluation.run ctx (depth + 1) (.quote (.nat n)) = some ⟨.nat n, .quote (.nat n)⟩ := by
    rw [Evaluation.run.eq_def]
  have runArgs : EvaluatedArguments.run ctx (depth + 1) args =
      some ⟨[.nat a, .nat b], .cons (.quote (.nat a)) (.cons (.quote (.nat b)) .nil)⟩ := by
    simp [args, EvaluatedArguments.run.eq_def, runQuoted]
  unfold eval evaluate
  rw [defs, ground]
  change (Evaluation.run ctx (depth + 1) (.call "+" args)).map Sigma.fst = _
  rw [runCall, runArgs]
  calc
    _ = Level1.baseEval "+" [.nat a, .nat b] := by
      simp
      split
      · rename_i _ computed
        exact computed.symm
      · rename_i computed
        exact computed.symm
    _ = _ := rfl

theorem tryGround_quoted_add {ctrl : Control} (box : Level8.Hypbox) (a b : Nat) (iffp : Bool)
    (depth : 0 < ctrl.world.depth) (enabled : ctrl.world.noexec.contains "+" = false)
    (spine : definitionSpine ctrl.world ctrl.ctx = true) (defs : definitionsGuard ctrl.ctx = true)
    (arity : ctrl.ctx.hasArity "+" 2 = true) :
    let term := binary "+" (.quote (.nat a)) (.quote (.nat b))
    tryGround ctrl box term iffp =
      if a + b < 1073741824 then
        some (some (.ground ⟨box, term, resultTerm iffp (.nat (a + b)), iffp⟩ ctrl.world.depth))
      else none := by
  let term := binary "+" (.quote (.nat a)) (.quote (.nat b))
  have nonzero : (ctrl.world.depth == 0) = false :=
    Bool.eq_false_iff.mpr (fun zero => Nat.ne_of_gt depth (beq_iff_eq.mp zero))
  have ground : term.wellFormed ctrl.ctx.hasArity (fun _ => false) = true := by
    simpa [term, binary, Term.wellFormed, Arguments.wellFormed, Arguments.length, functionName] using arity
  have evalEq : eval ctrl.ctx ctrl.world.depth term =
      if a + b < 1073741824 then some (.nat (a + b)) else none := by
    rw [← Nat.succ_pred_eq_of_pos depth]
    exact eval_quoted_add _ _ _ _ defs arity
  change tryGround ctrl box term iffp = _
  unfold tryGround
  have groundCall :
      (Term.call "+" (.cons (.quote (.nat a)) (.cons (.quote (.nat b)) .nil))).wellFormed
        ctrl.ctx.hasArity (fun _ => false) = true := ground
  simp only [term, binary, nonzero, noexec, enabled, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    spine, defs, groundCall, Bool.and_self]
  change (do
    let value ← GroundRuntime.attempt ctrl.ctx ctrl.world.depth term
    pure (value.bind _)) = _
  have runMap : (Evaluation.run ctrl.ctx ctrl.world.depth term).map Sigma.fst =
      if a + b < 1073741824 then some (.nat (a + b)) else none := by
    simpa only [eval, evaluate, defs, ground, Bool.and_self, ↓reduceIte] using evalEq
  have quoteRun (n : Nat) :
      GroundRuntime.attempt ctrl.ctx ctrl.world.depth (.quote (.nat n)) = some (some (.nat n)) := by
    rw [GroundRuntime.attempt.eq_def, ← Nat.succ_pred_eq_of_pos depth, Evaluation.run.eq_def]
  by_cases bound : a + b < 1073741824
  · rw [ite_eq_left bound] at runMap ⊢
    cases run : Evaluation.run ctrl.ctx ctrl.world.depth term with
    | none => simp [run] at runMap
    | some result =>
      obtain ⟨value, evaluation⟩ := result
      have valueEq : value = .nat (a + b) := by simpa [run] using runMap
      subst value
      rw [GroundRuntime.attempt_of_run run]
      cases iffp <;> simp [resultTerm, Object.nil]
  · rw [ite_eq_right bound] at runMap ⊢
    have run : Evaluation.run ctrl.ctx ctrl.world.depth term = none := by
      cases found : Evaluation.run ctrl.ctx ctrl.world.depth term <;> simp_all
    have argsRun : GroundRuntime.attemptArgs ctrl.ctx ctrl.world.depth
        (.cons (.quote (.nat a)) (.cons (.quote (.nat b)) .nil)) =
          some (some [.nat a, .nat b]) := by
      simp only [GroundRuntime.attemptArgs.eq_def, quoteRun]
      rfl
    have lookupPlus : initialArities.lookup "+" = some 2 := by decide
    have hard : GroundRuntime.attempt ctrl.ctx ctrl.world.depth term = none := by
      rw [GroundRuntime.attempt.eq_def, run]
      simp [term, binary, Nat.ne_of_gt depth, argsRun, lookupPlus, GroundRuntime.addOverflows,
        Object.natFix, Nat.le_of_not_gt bound]
    rw [hard]
    rfl

end Silmaril.Milawa.ClauseRewrite.Live.Proofs
