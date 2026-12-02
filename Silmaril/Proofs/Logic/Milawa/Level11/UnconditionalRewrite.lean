module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Unconditional.Defs
import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms

public section

namespace Silmaril.Milawa.Level11.Rewrite.Unconditional.Proofs

open Level1 (Appeal)

private theorem row_witness {ctx : Context} {worlds : List World} {selection : Selection}
    {mode : FirstMode} {before after : Clause} (ready : Level9.Wrapper.SourceContext ctx)
    (guard : rowOk ctx worlds selection mode before after = true)
    (input : GoalVector ctx [after]) : Nonempty (GoalVector ctx [before]) := by
  unfold rowOk at guard
  cases beforeClaim : clauseFormula before with
  | none => simp [beforeClaim] at guard
  | some goal =>
    cases afterClaim : clauseFormula after with
    | none => simp [beforeClaim, afterClaim] at guard
    | some claim =>
      cases computedEq : Level9.Live.compute
          (Level9.Mixed.worldContext ctx worlds selection.worldIndex) worlds selection.worldIndex
          selection.theoryName before with
      | none => simp [beforeClaim, afterClaim, computedEq] at guard
      | some computed =>
        simp only [beforeClaim, afterClaim, computedEq, Option.any_some] at guard
        have lower : Level9.Mixed.urewriteGuard worlds ctx goal [claim]
            ⟨before, after, selection.theoryName, selection.worldIndex⟩ = true := by
          simpa only [Level9.Mixed.urewriteGuard, Level9.Live.claimsGuard, computedEq]
            using (Bool.and_eq_true_iff.mp guard).1
        let child := input.singleProof afterClaim
        have proved : ∀ f ∈ [claim], Level1.Derives ctx f := by
          intro f member
          rcases List.mem_singleton.mp member with rfl
          exact Level1.level_contract (Level1.accepts_iff.mpr ⟨child.checked, child.claim_eq⟩)
        obtain ⟨_, _, proof, _, _, _, accepted⟩ := Level9.Mixed.urewrite_witness ready lower proved
        obtain ⟨checked, claimEq⟩ := Level1.accepts_iff.mp accepted
        exact ⟨⟨[proof], by simp [matchesGoals, goalFormulas, List.mapM_cons, beforeClaim, claimEq],
          by simp [Appeal.checkForest, checked]⟩⟩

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
      obtain ⟨head⟩ := row_witness ((Level9.Wrapper.checkContext_iff ctx).mp tables) row parts.1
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
      obtain ⟨head⟩ := row_witness ready firstOk residual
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
