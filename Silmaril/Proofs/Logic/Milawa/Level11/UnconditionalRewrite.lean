module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Thms
import Silmaril.Logic.Milawa.Level9.Live.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level11.Rewrite.Unconditional.Proofs

open Level1 (Appeal)

theorem forward_rowOk {ctx : Context} {worlds : List World} {selection : Selection}
    {original : Clause} {out : ForwardResult} (made : forward ctx worlds selection original = some out)
    (fast : Bool) : rowOk ctx worlds selection (out.mode fast) original out.result = true := by
  cases computedEq : compute ctx worlds selection original with
  | none => simp [forward, computedEq] at made
  | some computed =>
    simp only [forward, computedEq] at made
    change (if forwardOk (Level9.Mixed.worldContext ctx worlds selection.worldIndex)
        computed original (computed.traces.map (·.header.rhs)) then
      some ⟨computed.traces.map (·.header.rhs), computed.traces.map ClauseRewrite.Live.TraceRecord.encode⟩
      else none) = some out at made
    split at made
    next guard =>
      cases made
      cases fast <;> simp [rowOk, computedEq, ForwardResult.mode, guard]
    next => contradiction

theorem row_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : FirstMode} {before after : Clause} (ready : Level9.Wrapper.SourceContext ctx)
    (guard : rowOk ctx worlds selection mode before after = true)
    (input : GoalVector ctx [after]) :
    ∃ (child parent : Appeal) (output : GoalVector ctx [before]),
      input.proofs = [child] ∧ output.proofs = [parent] ∧
        RowWitness ctx worlds selection before after child parent := by
  cases computedEq : compute ctx worlds selection before with
  | none => simp [rowOk, computedEq] at guard
  | some computed =>
    simp only [rowOk, computedEq, Option.any_some] at guard
    have localOk := (Bool.and_eq_true_iff.mp guard).1
    cases beforeClaim : clauseFormula before with
    | none => simp [forwardOk, beforeClaim] at localOk
    | some goal =>
      cases afterClaim : clauseFormula after with
      | none => simp [forwardOk, beforeClaim, afterClaim] at localOk
      | some claim =>
        simp only [forwardOk, beforeClaim, afterClaim, Option.any_some] at localOk
        obtain ⟨child, ordered⟩ := List.length_eq_one_iff.mp input.proofs_length
        have checked := input.checked
        have matched := input.matchesGoals_eq
        rw [ordered] at checked matched
        have childClaim : claim = child.claim := by
          simpa [matchesGoals, goalFormulas, List.mapM_cons, afterClaim] using matched
        have childOK : Level1.level.Accepts ctx child claim :=
          Level1.accepts_iff.mpr ⟨by simpa [Appeal.checkForest] using checked, childClaim.symm⟩
        obtain ⟨parent, built, accepted⟩ := Level9.Live.Computation.build_checked localOk
          (Level8.Mixed.sourceContext_local ready _) (Level8.Mixed.local_accepts_iff.mpr childOK)
        obtain ⟨parentOk, claimEq⟩ := Level1.accepts_iff.mp (Level8.Mixed.local_accepts_iff.mp accepted)
        let output : GoalVector ctx [before] := ⟨[parent], by
          simp [matchesGoals, goalFormulas, List.mapM_cons, beforeClaim, claimEq],
          by simp [Appeal.checkForest, parentOk]⟩
        exact ⟨child, parent, output, ordered, rfl, computed, computedEq, built⟩

theorem first_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : FirstMode} {old current : Goals} (tables : Level9.Wrapper.checkContext ctx = true)
    (guard : firstOk ctx worlds selection mode old current = true) (input : GoalVector ctx current) :
    ∃ output : GoalVector ctx old, output.proofs.drop 1 = input.proofs.drop 1 := by
  cases old with
  | nil => simp [firstOk] at guard
  | cons before tail =>
    cases current with
    | nil => simp [firstOk] at guard
    | cons after rest =>
      have ⟨projection, row⟩ := Bool.and_eq_true_iff.mp guard
      have sameTail : rest = tail := by
        simpa [urewriteFirstProjectionOk] using (Bool.and_eq_true_iff.mp projection).2
      subst rest
      let parts := partitionUrewriteFirst after tail input
      obtain ⟨_, _, head, _, _, _⟩ := row_witness ((Level9.Wrapper.checkContext_iff ctx).mp tables) row parts.1
      exact ⟨rebuildFirst head parts.2, (rebuildFirst_tail head parts.2).trans rfl⟩

private theorem rows_witness {ctx : Context} {worlds : List World} {selection : Selection}
    (ready : Level9.Wrapper.SourceContext ctx) {old current : Goals}
    (rows : UrewriteRows ctx old current) :
    ∀ {modes}, rowsOk ctx worlds selection modes old current = true → Nonempty (GoalVector ctx old) := by
  induction rows with
  | nil => exact fun _ => ⟨⟨[], rfl, rfl⟩⟩
  | cons residual rest ih =>
    intro modes guard
    cases modes with
    | nil => simp [rowsOk] at guard
    | cons mode modes =>
      have ⟨firstOk, restOk⟩ := Bool.and_eq_true_iff.mp guard
      obtain ⟨_, _, head, _, _, _⟩ := row_witness ready firstOk residual
      obtain ⟨tail⟩ := ih restOk
      exact ⟨head.append tail⟩

theorem all_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : AllMode} {old current : Goals} (tables : Level9.Wrapper.checkContext ctx = true)
    (guard : allOk ctx worlds selection mode old current = true) (input : GoalVector ctx current) :
    Nonempty (GoalVector ctx old) := by
  have ⟨projection, rows⟩ := Bool.and_eq_true_iff.mp guard
  obtain ⟨_, lengths, _⟩ := urewriteAllProjection_iff.mp projection
  exact rows_witness ((Level9.Wrapper.checkContext_iff ctx).mp tables)
    (partitionUrewriteAll old current lengths input) rows

end Silmaril.Milawa.Level11.Rewrite.Unconditional.Proofs
