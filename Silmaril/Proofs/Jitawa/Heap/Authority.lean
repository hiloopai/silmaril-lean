module

public import Silmaril.Jitawa.Heap.Defs

/-!
# Proofs: certified epoch promotion

Proofs for the authority part of `Silmaril.Jitawa.Heap.Thms`: the checker moves only by a
certified promotion to the next level, and reaching a level from level 1 takes a certified chain
through every level in between. Nothing imports this module except that header.
-/

public section

namespace Silmaril.Proofs.Jitawa.Heap

open Silmaril.Jitawa.Heap

variable {D : Type}

theorem checker_moves_only_by_certified_promotion {s s' : AuthorityState D}
    {c : EpochPromotionClaim D} (h : AuthorityStep s c s') (hmove : s'.checker ≠ s.checker) :
    c.Certified ∧ c.source = s.checker ∧ s'.checker = c.target ∧ s'.world = c.checkpoint := by
  cases h with
  | promote hc hs => exact ⟨hc, hs, rfl, rfl⟩
  | hold _ => exact absurd rfl hmove

theorem not_accepted_preserves_checker {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') (hout : c.outcome ≠ .accepted) :
    s'.checker = s.checker ∧ s'.world = s.world := by
  cases h with
  | promote hc _ => exact absurd hc.1 hout
  | hold _ => exact ⟨rfl, rfl⟩

theorem level_skip_impossible {s s' : AuthorityState D} {c : EpochPromotionClaim D}
    (h : AuthorityStep s c s') :
    s.checker.level ≤ s'.checker.level ∧ s'.checker.level ≤ s.checker.level + 1 := by
  cases h with
  | promote hc hs =>
    show _ ≤ c.target.level ∧ c.target.level ≤ _
    rw [hc.2.1, hs]
    exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  | hold _ => exact ⟨Nat.le_refl _, Nat.le_succ _⟩

theorem run_certified_chain {s s' : AuthorityState D} {cs : List (EpochPromotionClaim D)}
    (h : AuthorityRun s cs s') :
    ∃ chain, chain.Sublist cs ∧ CertifiedChain s.checker.level s'.checker.level chain := by
  induction h with
  | nil => exact ⟨[], List.Sublist.slnil, .nil⟩
  | cons step _ ih =>
    obtain ⟨chain, hsub, hchain⟩ := ih
    cases step with
    | promote hc hs =>
      refine ⟨_ :: chain, hsub.cons_cons _, .cons hc (by rw [hs]) ?_⟩
      rw [← hs, ← hc.2.1]
      exact hchain
    | hold _ => exact ⟨chain, hsub.cons _, hchain⟩

theorem certifiedChain_length {l m : Nat} {cs : List (EpochPromotionClaim D)}
    (h : CertifiedChain l m cs) : l + cs.length = m := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.length_cons]; omega

theorem certifiedChain_certified {l m : Nat} {cs : List (EpochPromotionClaim D)}
    (h : CertifiedChain l m cs) : ∀ c ∈ cs, c.Certified := by
  induction h with
  | nil => intro c hc; cases hc
  | cons hc _ _ ih =>
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hc
    · exact ih c' hc'

theorem reach_level_requires_certified_chain {s s' : AuthorityState D}
    {cs : List (EpochPromotionClaim D)} (h : AuthorityRun s cs s') (h1 : s.checker.level = 1)
    {k : Nat} (hk : s'.checker.level = k) :
    ∃ chain, chain.Sublist cs ∧ chain.length = k - 1 ∧ (∀ c ∈ chain, c.Certified) ∧
      CertifiedChain 1 k chain := by
  obtain ⟨chain, hsub, hchain⟩ := run_certified_chain h
  rw [h1, hk] at hchain
  have hlen := certifiedChain_length hchain
  exact ⟨chain, hsub, by omega, certifiedChain_certified hchain, hchain⟩

end Silmaril.Proofs.Jitawa.Heap
