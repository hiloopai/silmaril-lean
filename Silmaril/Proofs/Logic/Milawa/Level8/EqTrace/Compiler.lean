module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Compiler
public import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Level8.EqTrace.Recipe
import all Silmaril.Logic.Milawa.Level8.EqTrace.Compiler

public section

namespace Silmaril.Milawa.Level8.EqTrace.Proofs

theorem compile_step_of_guard {box : Hypbox} {ends : Endpoints} {method : Method}
    {children : List Endpoints} (proofs : Children box children)
    (h : stepGuard box method ends children = true) :
    ∃ recipe, compileStep box ends method proofs = some recipe := by
  cases proofs with
  | nil =>
    simp only [stepGuard] at h
    obtain ⟨choice, selected⟩ := Option.isSome_iff_exists.mp h
    simp only [compileStep]
    split
    · exact ⟨_, rfl⟩
    · rename_i missing
      rw [selected] at missing
      contradiction
  | @cons first rest p ps =>
    cases ps with
    | nil =>
      cases method <;> simp_all [stepGuard, compileStep]
    | @cons second rest q qs =>
      cases qs with
      | nil => cases method <;> simp_all [stepGuard, compileStep]
      | cons => cases method <;> simp_all [stepGuard]

mutual
  private theorem compile_exists {ctx : Context} {box : Hypbox} (tree : Tree)
      (h : tree.guard ctx box = true) : ∃ recipe, compileTree box tree = some recipe := by
    cases tree with
    | node method ends children =>
      simp only [Tree.guard, Bool.and_eq_true] at h
      obtain ⟨proofs, compiled⟩ := compile_forest_exists children h.2
      obtain ⟨recipe, built⟩ := compile_step_of_guard proofs h.1.2
      exact ⟨recipe, by simp [compileTree, compiled, bind, Option.bind, built] <;> rfl⟩

  private theorem compile_forest_exists {ctx : Context} {box : Hypbox} (trees : List Tree)
      (h : forestGuard trees ctx box = true) :
      ∃ proofs, compileForest box trees = some proofs := by
    cases trees with
    | nil => exact ⟨.nil, rfl⟩
    | cons child rest =>
      simp only [forestGuard, Bool.and_eq_true] at h
      obtain ⟨proof, checkedChild⟩ := compile_exists child h.1
      obtain ⟨proofs, checkedRest⟩ := compile_forest_exists rest h.2
      exact ⟨.cons proof proofs, by
        simp [compileForest, checkedChild, checkedRest, bind, Option.bind, pure]⟩
end

theorem prepare_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (h : sourceGuard ctx box tree = true) : ∃ recipe, prepare ctx box tree = some recipe := by
  obtain ⟨recipe, compiled⟩ := compile_exists tree (Bool.and_eq_true_iff.mp h).2
  exact ⟨recipe, by simp [prepare, h, compiled]⟩

private theorem selected_has_box {method : Method} {ends : Endpoints} {box : Hypbox}
    (h : (selectHypothesis method ends box).isSome = true) : box.formula.isSome = true := by
  obtain ⟨choice, eqn⟩ := Option.isSome_iff_exists.mp h
  rw [← (ordered_hypothesis_spec eqn).1, choice.formula_eq]
  rfl

theorem guard_has_box {ctx : Context} {box : Hypbox} (tree : Tree)
    (h : tree.guard ctx box = true) : box.formula.isSome = true := by
  cases tree with
  | node method ends children =>
    simp only [Tree.guard, Bool.and_eq_true] at h
    cases children with
    | nil => exact selected_has_box h.1.2
    | cons first rest =>
      exact guard_has_box first (Bool.and_eq_true_iff.mp h.2).1
termination_by structural tree

private theorem constant_refutation_exists {ends : Endpoints}
    (h : constantContradictionGuard ends = true) :
    (constantRefutation ends).isSome = true := by
  obtain ⟨lhs, rhs, mode⟩ := ends
  cases mode with
  | true =>
    change ((lhs == nilTerm) && (rhs == truthTerm)) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp [constantRefutation, h.1, h.2]
  | false =>
    cases lhs <;> cases rhs <;> try contradiction
    case quote.quote a b =>
      change (!(a == b)) = true at h
      have different : a ≠ b := by simpa using h
      simp [constantRefutation, different] <;> rfl

private theorem complement_refutation_exists {ends : Endpoints}
    (h : complementaryGuard ends = true) :
    (complementaryRefutation ends).isSome = true := by
  unfold complementaryRefutation
  split
  · rename_i kind guts decoded
    have same : guts = ends.lhs := by simpa [complementaryGuard, decoded] using h
    simp [same]
  · rename_i missing
    simp [complementaryGuard, missing] at h

theorem refutation_exists {ends : Endpoints} (h : contradictionGuard ends = true) :
    ∃ r, refutation ends = some r := by
  apply Option.isSome_iff_exists.mp
  cases hc : constantRefutation ends with
  | some p => simp [refutation, hc]
  | none =>
    rcases Bool.or_eq_true_iff.mp h with left | right
    · have := constant_refutation_exists left
      simp [hc] at this
    · simpa [refutation, hc] using complement_refutation_exists right

theorem refute_relation_of_guard {box : Hypbox} {ends : Endpoints} {goal : Formula}
    (p : Recipe (ends.formula box)) (contradiction : contradictionGuard ends = true)
    (hg : box.formula = some goal) : ∃ recipe, refuteRelation box ends p = some ⟨goal, recipe⟩ := by
  obtain ⟨r, hr⟩ := refutation_exists contradiction
  simp only [refuteRelation, hr, bind, Option.bind]
  split
  · rename_i missing
    rw [hg] at missing
    contradiction
  · rename_i found hfound
    have same := Option.some.inj (hfound.symm.trans hg)
    subst found
    exact ⟨_, rfl⟩

theorem prepare_contradiction_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (h : sourceGuard ctx box tree = true) (contradiction : contradictionGuard tree.ends = true) :
    ∃ (goal : Formula) (recipe : Recipe goal), box.formula = some goal ∧
      prepareContradiction ctx box tree = some ⟨goal, recipe⟩ := by
  obtain ⟨p, hp⟩ := prepare_of_guard h
  obtain ⟨goal, hg⟩ := Option.isSome_iff_exists.mp
    (guard_has_box tree (Bool.and_eq_true_iff.mp h).2)
  obtain ⟨recipe, built⟩ := refute_relation_of_guard p contradiction hg
  exact ⟨goal, recipe, hg, by simp [prepareContradiction, hp, bind, Option.bind, built]⟩

theorem lower_spec {ctx : Context} {box : Hypbox} {tree : Tree} {appeal : Level1.Appeal}
    (h : lower ctx box tree = some appeal) :
    sourceGuard ctx box tree = true ∧ Level1.level.Accepts ctx appeal (tree.ends.formula box) := by
  cases hp : prepare ctx box tree with
  | none => simp [lower, hp] at h
  | some recipe =>
    simp only [lower, hp, bind, Option.bind] at h
    split at h
    · obtain rfl := Option.some.inj h
      refine ⟨?_, recipe_accepted recipe ‹_›⟩
      by_cases valid : sourceGuard ctx box tree = true
      · exact valid
      · simp [prepare, valid] at hp
    · contradiction

theorem prepare_contradiction_goal {ctx : Context} {box : Hypbox} {tree : Tree}
    {goal : Formula} {recipe : Recipe goal}
    (h : prepareContradiction ctx box tree = some ⟨goal, recipe⟩) :
    box.formula = some goal := by
  simp only [prepareContradiction] at h
  cases hp : prepare ctx box tree with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, bind, Option.bind, refuteRelation] at h
    cases hr : refutation tree.ends with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      split at h
      · contradiction
      · rename_i found hfound
        have same := congrArg Sigma.fst (Option.some.inj h)
        exact hfound.trans (congrArg some same)

theorem lower_contradiction_spec {ctx : Context} {box : Hypbox} {tree : Tree}
    {appeal : Level1.Appeal} (h : lowerContradiction ctx box tree = some appeal) :
    ∃ goal, box.formula = some goal ∧ Level1.level.Accepts ctx appeal goal := by
  cases hp : prepareContradiction ctx box tree with
  | none => simp [lowerContradiction, hp] at h
  | some package =>
    obtain ⟨goal, recipe⟩ := package
    simp only [lowerContradiction, hp, bind, Option.bind] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨goal, prepare_contradiction_goal hp, recipe_accepted recipe ‹_›⟩
    · contradiction

end Silmaril.Milawa.Level8.EqTrace.Proofs
