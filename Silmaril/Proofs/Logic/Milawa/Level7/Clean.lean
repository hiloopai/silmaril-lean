module

public import Silmaril.Logic.Milawa.ClauseRules.Frontier.Defs
public import Silmaril.Logic.Milawa.Level6.Context.Defs
import Silmaril.Logic.Milawa.ClauseRules.Frontier.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Proofs.Logic.Milawa.Builders.Prop
import Silmaril.Proofs.Logic.Milawa.Builders.Equality
import Silmaril.Proofs.Logic.Milawa.Level6.Literals

public section

namespace Silmaril.Milawa.ClauseRules.Level7.Proofs

open Builders Builders.Proofs Level1
open Level6 (SourceContext)
open Level6.Proofs (complementPair negativePair negativeStandardize obviousDerives
  replaceLiteralLaw wfNegativeGut)

local infix:64 " ≐ " => Formula.pequal
local infixr:55 " ⋎ " => Formula.por

variable {ctx : Context}

private theorem normalizeImplies (ready : SourceContext ctx) (term : Term)
    (wf : TermOK ctx term) : Derives ctx ((normalize term ≐ nilTerm) ⋎ literal term) := by
  fun_induction normalize term with
  | case1 term _ =>
    exact commute (schema (mkWfEq wf rfl))
  | case2 term gut outer _ =>
    exact replaceLiteralLaw ready (negativeStandardize ready outer wf)
  | case3 term gut outer inner innerNeg ih =>
    have wg := wfNegativeGut outer wf
    have wi := wfNegativeGut innerNeg wg
    have doubleNeg := cut (commute (negativePair ready innerNeg wg).1)
      (negativePair ready outer wf).2
    exact commute (cut doubleNeg (commute (ih wi)))

private theorem normalizedWf (ready : SourceContext ctx) {clause : List Term}
    (wf : TermsOK ctx clause) : TermsOK ctx (clause.map normalize) := by
  intro term member
  obtain ⟨original, m, rfl⟩ := List.mem_map.1 member
  exact (wfEq (wfOr (derives_wellFormed (normalizeImplies ready original (wf original m)))).1).1

private theorem complementMember {clause : List Term} (h : hasComplement clause = true) :
    ∃ a ∈ clause, complement a ∈ clause := by
  induction clause with
  | nil => contradiction
  | cons a tail ih =>
    rcases Bool.or_eq_true_iff.1 h with head | rest
    · exact ⟨a, List.mem_cons_self, List.mem_cons_of_mem _ (List.contains_iff_mem.1 head)⟩
    · obtain ⟨a, ma, mc⟩ := ih rest
      exact ⟨a, List.mem_cons_of_mem _ ma, List.mem_cons_of_mem _ mc⟩

private theorem deduplicatedSubset (clause : List Term) :
    ∀ t ∈ removeDuplicateLiterals clause, t ∈ clause := by
  induction clause with
  | nil => simp [removeDuplicateLiterals]
  | cons head tail ih =>
    rw [removeDuplicateLiterals]
    split
    · exact fun t m => List.mem_cons_of_mem _ (ih t m)
    · intro t m
      exact (List.mem_cons.1 m).elim
        (fun e => e ▸ List.mem_cons_self) (fun q => List.mem_cons_of_mem _ (ih t q))

private theorem survivorsCover (todo kept : List (List Term)) :
    ∀ clause ∈ todo ++ kept, ∃ survivor ∈ removeSupersets todo kept, ∀ t ∈ survivor, t ∈ clause := by
  induction todo generalizing kept with
  | nil =>
    intro clause member
    exact ⟨clause, List.mem_reverse.2 member, fun _ h => h⟩
  | cons candidate tail ih =>
    intro clause member
    rw [List.cons_append, List.mem_cons] at member
    rw [removeSupersets]
    split
    next drop =>
      rcases member with rfl | remaining
      · obtain ⟨other, mo, subset⟩ :
            ∃ other ∈ tail ++ kept, ∀ t ∈ other, t ∈ clause := by
          simp only [Bool.or_eq_true, List.any_eq_true, isSubset, List.all_eq_true,
            List.contains_iff_mem] at drop
          rcases drop with ⟨other, m, s⟩ | ⟨other, m, s⟩
          · exact ⟨other, List.mem_append_left _ m, s⟩
          · exact ⟨other, List.mem_append_right _ m, s⟩
        obtain ⟨survivor, m, s⟩ := ih kept other mo
        exact ⟨survivor, m, fun t h => subset t (s t h)⟩
      · exact ih kept clause remaining
    next =>
      apply ih (candidate :: kept) clause
      rcases member with rfl | earlier
      · exact List.mem_append_right _ List.mem_cons_self
      · exact (List.mem_append.1 earlier).elim (List.mem_append_left _)
          (fun m => List.mem_append_right _ (List.mem_cons_of_mem _ m))

private theorem weakenClause {source target : List Term} (d : ClauseDerives ctx source)
    (wf : TermsOK ctx target) (subset : ∀ t ∈ source, t ∈ target) :
    ClauseDerives ctx target := by
  apply clauseSubset d _ wf subset
  intro empty
  cases source with
  | nil => obtain ⟨_, eq, _⟩ := d; contradiction
  | cons head tail => simpa [empty] using subset head List.mem_cons_self

theorem cleanDerives (ready : SourceContext ctx) (frontier : List (List Term))
    (frontierWf : ∀ clause ∈ frontier, TermsOK ctx clause)
    (proofs : ∀ clause ∈ cleanFrontier frontier, ClauseDerives ctx clause) :
    ∀ clause ∈ frontier, ClauseDerives ctx clause := by
  unfold cleanFrontier at proofs
  dsimp only at proofs
  split at proofs
  · exact proofs
  · intro clause member
    let normalized := clause.map normalize
    have wf := frontierWf clause member
    have wNorm : TermsOK ctx normalized := normalizedWf ready wf
    apply restoreMappedClause normalize (fun t m => normalizeImplies ready t (wf t m))
    change ClauseDerives ctx normalized
    cases obviousEq : normalized.any obvious with
    | true =>
      obtain ⟨t, m, ob⟩ := List.any_eq_true.1 obviousEq
      exact fromLiteral (obviousDerives ready ob (wNorm t m)) wNorm m
    | false =>
      cases complementEq : hasComplement normalized with
      | true =>
        obtain ⟨a, ha, hb⟩ := complementMember complementEq
        exact fromPair (complementPair ready (wNorm a ha)) wNorm ha hb
      | false =>
        let trimmed := normalized.filter (fun t => !absurdLiteral t)
        let candidates := (((frontier.map (List.map normalize)).filter
          (fun c => !(c.any obvious || hasComplement c))).map
            (List.filter (fun t => !absurdLiteral t))).map removeDuplicateLiterals
        have inNormalized : normalized ∈ frontier.map (List.map normalize) :=
          List.mem_map_of_mem member
        have inKept : normalized ∈ (frontier.map (List.map normalize)).filter
            (fun c => !(c.any obvious || hasComplement c)) :=
          List.mem_filter.2 ⟨inNormalized, by simp [obviousEq, complementEq]⟩
        have inCandidates : removeDuplicateLiterals trimmed ∈ candidates :=
          List.mem_map_of_mem (List.mem_map_of_mem inKept)
        obtain ⟨survivor, ms, subset⟩ := survivorsCover candidates []
          (removeDuplicateLiterals trimmed) (by simpa using inCandidates)
        exact weakenClause (proofs survivor ms) wNorm (fun t m =>
          (List.mem_filter.1 (deduplicatedSubset trimmed t (subset t m))).1)

end Silmaril.Milawa.ClauseRules.Level7.Proofs
