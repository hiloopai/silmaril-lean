module

public import Silmaril.Logic.Milawa.Level4.Checker.Defs
import Silmaril.Logic.Milawa.Level3.Thms
import Silmaril.Logic.Milawa.Level4.AuxSplit.Thms
import Silmaril.Logic.Milawa.Level4.CaseSplit.Thms
import Silmaril.Logic.Milawa.Level4.LimsplitCutoff.Thms
import Silmaril.Logic.Milawa.Level4.ReplaceLiteral.Thms
import Silmaril.Logic.Milawa.Level4.SplitExtensions.Thms
import Silmaril.Logic.Milawa.Level4.IffLiteral.Thms
import Silmaril.Logic.Milawa.Level4.NegativeTerm.Thms
import Silmaril.Logic.Milawa.Level4.CCStepLemmas.Thms
import Silmaril.Logic.Milawa.Level4.EvalLemmas.Thms
import Silmaril.Logic.Milawa.Level4.ObviousTerm.Thms
import Silmaril.Logic.Milawa.Level4.RewriteTrace.Thms
import Silmaril.Logic.Milawa.Level4.FactorLemmas.Thms
import Silmaril.Logic.Milawa.Level4.NamedCongruence.Thms
import Silmaril.Logic.Milawa.Level4.FormulaFromClause.Thms

public section

namespace Silmaril.Milawa.Level4.Proofs

theorem step_iff_source (ctx : Context) (method : Level1.Method) (claim : Formula)
    (premises : List Formula) (extras : Extras) :
    step ctx method claim premises extras = true ↔ SourceStep ctx method claim premises extras := by
  cases h : route method
  case inherited => cases extras <;> simp [step, SourceStep, h, Level3.step_iff_source]
  all_goals
    simp [step, SourceStep, h, AuxSplit.sourceOk_iff, ReplaceLiteral.sourceOk_iff,
      CaseSplit.sourceOk_iff, LimsplitCutoff.sourceOk_iff, SplitExtensions.sourceOk_iff,
      IffLiteral.sourceOk_iff, NegativeTerm.sourceOk_iff, CCStepLemmas.sourceOk_iff,
      EvalLemmas.sourceOk_iff, ObviousTerm.sourceOk_iff, RewriteTrace.sourceOk_iff,
      FactorLemmas.sourceOk_iff, NamedCongruence.sourceOk_iff, FormulaFromClause.sourceOk_iff]

theorem step_derives {ctx : Context} {method : Level1.Method} {claim : Formula}
    {premises : List Formula} {extras : Extras} (ready : SourceContext ctx)
    (accepted : step ctx method claim premises extras = true)
    (children : ∀ f ∈ premises, Level1.Derives ctx f) : Level1.Derives ctx claim := by
  have wrapper := (checkContext_iff ctx).mpr ready
  cases h : route method <;> simp only [step, h, Bool.and_eq_true] at accepted
  · exact AuxSplit.derives wrapper accepted.2 children
  · exact ReplaceLiteral.derives wrapper accepted.2 children
  · exact LimsplitCutoff.derives accepted.2 children
  · exact CaseSplit.derives ready.caseSplit accepted.2 children
  · exact SplitExtensions.derives ready accepted.2 children
  · exact IffLiteral.derives ready accepted.2 children
  · exact NegativeTerm.derives ready accepted.2
  · exact CCStepLemmas.derives ready accepted.2 children
  · exact EvalLemmas.derives ready accepted.2 children
  · exact ObviousTerm.derives ready accepted.2
  · exact RewriteTrace.derives ready accepted.2 children
  · exact FactorLemmas.derives ready accepted.2 children
  · exact NamedCongruence.derives ready accepted.2 children
  · exact FormulaFromClause.derives ready accepted.2 children
  · cases extras <;> try contradiction
    exact Level3.step_derives (SourceContext.toLevel3 ready) accepted children

mutual
  private theorem tree_source (ctx : Context) (a : Appeal) :
      checkTree ctx a = true ↔ SourceTree ctx a := by
    cases a with
    | node method claim children extras =>
      rw [checkTree, Bool.and_eq_true, step_iff_source, forest_source ctx children]
      exact ⟨fun ⟨h, hs⟩ => .node h hs, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩

  private theorem forest_source (ctx : Context) (xs : List Appeal) :
      checkForest ctx xs = true ↔ ∀ a ∈ xs, SourceTree ctx a := by
    cases xs with
    | nil => simp [checkForest]
    | cons a xs =>
      rw [checkForest, Bool.and_eq_true, tree_source ctx a, forest_source ctx xs]
      exact ⟨fun ⟨h, hs⟩ f mem => (List.mem_cons.mp mem).elim (· ▸ h) (hs f),
        fun h => ⟨h _ (by simp), fun _ mem => h _ (List.mem_cons_of_mem _ mem)⟩⟩
end

theorem accepts_iff_source (ctx : Context) (a : Appeal) (claim : Formula) :
    level.Accepts ctx a claim ↔ SourceContext ctx ∧ SourceTree ctx a ∧ a.claim = claim := by
  change ((if checkContext ctx && checkTree ctx a then some a.claim else none) = some claim) ↔ _
  by_cases wrapped : (checkContext ctx && checkTree ctx a) = true
  · rw [ite_eq_left wrapped, Option.some.injEq]
    have h := Bool.and_eq_true_iff.mp wrapped
    exact ⟨fun eq => ⟨(checkContext_iff ctx).mp h.1, (tree_source ctx a).mp h.2, eq⟩,
      fun h => h.2.2⟩
  · rw [ite_eq_right wrapped]
    constructor
    · intro impossible; contradiction
    · intro h
      exact False.elim (wrapped (Bool.and_eq_true_iff.mpr
        ⟨(checkContext_iff ctx).mpr h.1, (tree_source ctx a).mpr h.2.1⟩))

private theorem tree_derives {ctx : Context} {a : Appeal} (ready : SourceContext ctx)
    (h : SourceTree ctx a) : Level1.Derives ctx a.claim := by
  induction h with
  | node accepted _ ih =>
    apply step_derives ready ((step_iff_source _ _ _ _ _).mpr accepted)
    intro f mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    exact ih p hp

theorem contract : level.Contract := by
  intro ctx a claim accepted
  obtain ⟨ready, tree, rfl⟩ := (accepts_iff_source ctx a claim).mp accepted
  exact tree_derives ready tree

end Silmaril.Milawa.Level4.Proofs
