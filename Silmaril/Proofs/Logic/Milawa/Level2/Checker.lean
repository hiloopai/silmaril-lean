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

theorem reduce_step {ctx : Context} {method : Level1.Method} {claim : Formula}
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

private theorem forest_witness {ctx : Context} (fs : List Formula)
    (derived : ∀ f ∈ fs, Level1.Derives ctx f) :
    ∃ ws, ws.map Level1.Appeal.claim = fs ∧ Level1.Appeal.checkForest ctx ws = true := by
  induction fs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons f fs ih =>
    obtain ⟨w, accepts⟩ := Level1.derives_witness (derived f (by simp))
    obtain ⟨checked, conclusion⟩ := Level1.accepts_iff.mp accepts
    obtain ⟨ws, claims, checks⟩ := ih (fun g mem => derived g (List.mem_cons_of_mem f mem))
    exact ⟨w :: ws, by simp [conclusion, claims],
      by simp [Level1.Appeal.checkForest, checked, checks]⟩

theorem step_derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Level1.Extras}
    (accepted : step ctx method claim premises extras = true)
    (derived : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  obtain ⟨ws, claims, checks⟩ := forest_witness premises derived
  obtain ⟨_, _, witness⟩ := reduce_step (by simpa only [claims] using accepted) checks
  exact Level1.level_contract witness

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

theorem derives_of_shape {ctx : Context} {tag : String} {result : Pattern}
    {premises : List Pattern} {supplied : List Nat}
    (shape : (ruleFor tag).map Rule.shape = some (tag, result, premises, supplied))
    (env : Nat → Formula) (wf : (result.substitute env).wellFormed ctx.hasArity = true)
    (suppliedWf : ∀ i ∈ supplied, (env i).wellFormed ctx.hasArity = true)
    (children : ∀ f ∈ premises.map (Pattern.substitute env), Level1.Derives ctx f) :
    Level1.Derives ctx (result.substitute env) := by
  cases found : ruleFor tag with
  | none => simp [found] at shape
  | some rule =>
    simp only [found, Option.map_some, Option.some.injEq, Rule.shape, Prod.mk.injEq] at shape
    obtain ⟨ht, hr, hp, hs⟩ := shape
    apply step_derives (method := .unsupported tag) (extras := .none) _ children
    refine (step_iff_source found _ _ _ _).2 ⟨syntax_of_arity wf, ?_⟩
    exact ⟨ht.symm, rfl, env, by rw [hr], by rw [hp], by simpa only [hs] using suppliedWf⟩

end Silmaril.Milawa.Level2.Proofs
