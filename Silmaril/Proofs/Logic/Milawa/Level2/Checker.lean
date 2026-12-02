module

public import Silmaril.Logic.Milawa.Level2.Checker.Defs
import Silmaril.Proofs.Logic.Milawa.Level2.Acceptance
import Silmaril.Proofs.Logic.Milawa.Level2.Recipe
import Silmaril.Logic.Milawa.Level1.Thms

public section

namespace Silmaril.Milawa.Level2.Proofs

private theorem certify_found {name : String} {rule : Rule}
    (found : ruleFor name = some rule) : rule.certified = true :=
  List.all_eq_true.mp rules_certified rule (List.mem_of_find?_eq_some found)

theorem step_iff_source {name : String} {rule : Rule} (found : ruleFor name = some rule)
    (ctx : Context) (claim : Formula) (premises : List Formula) (extras : Level1.Extras) :
    step ctx (.unsupported name) claim premises extras = true ↔
      claim.syntaxOk = true ∧ rule.SourceAccepts ctx name claim premises (nilExtras extras) := by
  simp only [step, found, Bool.and_eq_true,
    check_iff_source (certify_found found)]

private theorem reduce_step {ctx : Context} {method : Level1.Method} {claim : Formula}
    {children : List Level1.Appeal} {extras : Level1.Extras}
    (accepted : step ctx method claim (children.map Level1.Appeal.claim) extras = true)
    (checked : Level1.Appeal.checkForest ctx children = true) :
    ∃ witness, reduceStep ctx method claim children extras = some witness ∧
      Level1.level.Accepts ctx witness claim := by
  cases method
  case unsupported name =>
    cases found : ruleFor name with
    | none => simp [step, found] at accepted
    | some rule =>
      simp only [step, found, Bool.and_eq_true, Rule.check, Option.isSome_iff_exists] at accepted
      obtain ⟨syntaxOk, env, matched⟩ := accepted
      obtain ⟨_, _, shape, premises, supplied⟩ := matchStep_spec matched
      obtain ⟨witness, expanded, verifies⟩ :=
        expand_matched (certify_found found) shape premises supplied checked
      exact ⟨witness, by simp [reduceStep, syntaxOk, found, matched, expanded], verifies⟩
  all_goals
    simp only [step] at accepted
    simp only [reduceStep, accepted, ↓reduceIte]
    refine ⟨_, rfl, Level1.accepts_iff.mpr ⟨?_, rfl⟩⟩
    simp [Level1.Appeal.checkTree, accepted, checked]

mutual
  private theorem reduce_checked (ctx : Context) (a : Level1.Appeal)
      (checked : checkTree ctx a = true) :
      ∃ witness, reduce ctx a = some witness ∧ Level1.level.Accepts ctx witness a.claim := by
    cases a with
    | node method claim children extras =>
      simp only [checkTree, Bool.and_eq_true] at checked
      obtain ⟨ws, lowered, claims, verifies⟩ := reduce_forest_checked ctx children checked.2
      obtain ⟨w, reduced, accepted⟩ := reduce_step (method := method) (claim := claim) (extras := extras)
        (by simpa only [claims] using checked.1) verifies
      exact ⟨w, by simp [reduce, lowered, reduced], accepted⟩

  private theorem reduce_forest_checked (ctx : Context) (children : List Level1.Appeal)
      (checked : checkForest ctx children = true) :
      ∃ witnesses, reduceForest ctx children = some witnesses ∧
        witnesses.map Level1.Appeal.claim = children.map Level1.Appeal.claim ∧
        Level1.Appeal.checkForest ctx witnesses = true := by
    cases children with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons a as =>
      simp only [checkForest, Bool.and_eq_true] at checked
      obtain ⟨w, lowered, verifies⟩ := reduce_checked ctx a checked.1
      obtain ⟨ws, loweredTail, claims, checks⟩ := reduce_forest_checked ctx as checked.2
      obtain ⟨check, conclusion⟩ := Level1.accepts_iff.mp verifies
      exact ⟨w :: ws, by simp [reduceForest, lowered, loweredTail], by simp [conclusion, claims],
        by simp [Level1.Appeal.checkForest, check, checks]⟩
end

theorem reduction_preserves {ctx : Context} {a : Level1.Appeal} {claim : Formula}
    (accepted : level.Accepts ctx a claim) :
    ∃ witness, reduce ctx a = some witness ∧ Level1.level.Accepts ctx witness claim := by
  by_cases checked : checkTree ctx a = true
  · have shape : a.claim = claim := by simpa [Level.Accepts, level, checked] using accepted
    rw [← shape]
    exact reduce_checked ctx a checked
  · simp [Level.Accepts, level, checked] at accepted

end Silmaril.Milawa.Level2.Proofs
