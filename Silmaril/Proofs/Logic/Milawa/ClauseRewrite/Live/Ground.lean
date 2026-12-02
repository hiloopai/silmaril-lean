module

public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs

public section

namespace Silmaril.Milawa.ClauseRewrite.Live.Proofs

open Level8 (binary)
open Level8.Ground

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
      some (if a + b < 1073741824 then
        some (.ground ⟨box, term, resultTerm iffp (.nat (a + b)), iffp⟩ ctrl.world.depth)
        else none) := by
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
  change some ((eval ctrl.ctx ctrl.world.depth term).bind _) = _
  rw [evalEq]
  split
  · cases iffp <;> simp [resultTerm, Object.nil]
  · rfl

end Silmaril.Milawa.ClauseRewrite.Live.Proofs
