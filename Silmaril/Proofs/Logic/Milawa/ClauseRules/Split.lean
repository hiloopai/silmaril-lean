module

public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
import Silmaril.Logic.Milawa.Builders.Thms

public section

namespace Silmaril.Milawa.ClauseRules.Proofs

open Builders

private theorem clauseTree {clause : List Term} {f : Formula}
    (h : clauseFormula clause = some f) :
    ∃ tree : Disjunction, tree.formula = f ∧ tree.leaves = clause.map literal := by
  cases clause with
  | nil => contradiction
  | cons a rest =>
    refine ⟨Disjunction.ofList (literal a) (rest.map literal), ?_, ?_⟩
    · rw [Disjunction.ofList_formula]
      exact Option.some.inj h
    · exact Disjunction.ofList_leaves _ _

theorem reverseClause {ctx : Context} {clause : List Term} {claim input : Formula}
    (expected : clauseFormula clause = some claim) (premise : clauseFormula clause.reverse = some input)
    (d : Level1.Derives ctx input) : Level1.Derives ctx claim := by
  obtain ⟨source, hsource, sl⟩ := clauseTree premise
  obtain ⟨target, htarget, tl⟩ := clauseTree expected
  rw [← htarget]
  apply Disjunction.deriveOfSameLeaves source target (hsource ▸ d)
  intro f
  rw [sl, tl, List.map_reverse, List.mem_reverse]

private theorem splitDefault (todo done : List Term)
    (defaults : ∀ term ∈ todo, negativeGuts term = none ∧ ifParts term = none) :
    splitFrontier none todo done = [todo.reverse ++ done] := by
  induction todo generalizing done with
  | nil =>
    rw [splitFrontier.eq_def]
    rfl
  | cons a rest ih =>
    have current := defaults a List.mem_cons_self
    have tail := fun t ht => defaults t (List.mem_cons_of_mem a ht)
    have step : splitStep a rest done = .advance rest (a :: done) := by
      simp only [splitStep, current.1, current.2]
    rw [splitFrontier.eq_def]
    simp only [reduceCtorEq, ↓reduceIte]
    split
    · rename_i nextTodo nextDone equation
      rw [step] at equation
      cases equation
      rw [ih _ tail]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · rename_i _ _ _ _ _ _ equation
      rw [step] at equation
      contradiction

private theorem frontierSingleton {clause : List Term} {children : List Formula}
    (h : frontierFormulas [clause] = some children) :
    ∃ f, clauseFormula clause = some f ∧ children = [f] := by
  simp only [frontierFormulas, List.mapM_cons, List.mapM_nil] at h
  change (clauseFormula clause).bind (fun f => some [f]) = some children at h
  obtain ⟨f, hf, hchildren⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨f, hf, (Option.some.inj hchildren).symm⟩

theorem simpleSplitDefault {ctx : Context} {claim : Formula} {children : List Formula}
    {clause : List Term}
    (accepted : simpleSplitCheck ctx "CLAUSE.SIMPLE-SPLIT-BLDR" claim children (some clause) = true)
    (defaults : ∀ term ∈ clause, negativeGuts term = none ∧ ifParts term = none)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  simp only [simpleSplitCheck, Option.any, Bool.and_eq_true, splitGuard,
    decide_eq_true_eq] at accepted
  have frontier := accepted.2.2
  rw [splitDefault clause [] defaults, List.append_nil] at frontier
  obtain ⟨input, hp, rfl⟩ := frontierSingleton frontier
  exact reverseClause accepted.2.1.2 hp (premises _ List.mem_cons_self)

theorem simpleLimsplitZero {ctx : Context} {claim : Formula} {children : List Formula}
    {clause : List Term}
    (accepted : simpleLimsplitCheck ctx "CLAUSE.SIMPLE-LIMSPLIT-BLDR" claim children
      (some ⟨clause, 0⟩) = true)
    (premises : ∀ f ∈ children, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  simp only [simpleLimsplitCheck, Option.any, Bool.and_eq_true, splitGuard,
    decide_eq_true_eq] at accepted
  have frontier := accepted.2.2
  rw [splitFrontier.eq_def] at frontier
  simp only [List.reverse_nil, List.nil_append] at frontier
  obtain ⟨input, hp, rfl⟩ := frontierSingleton frontier
  rw [accepted.2.1.2] at hp
  exact (Option.some.inj hp).symm ▸ premises _ List.mem_cons_self

end Silmaril.Milawa.ClauseRules.Proofs
