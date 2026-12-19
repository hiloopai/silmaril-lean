module

public import Silmaril.Proofs.SSA.LoopConversion.TotalRound.WordKernel

/-! Comparing futures along an unread word.
Independent lemmas for Neel Krishnaswami's SSA-v2 pool semantics. -/

@[expose] public section
namespace SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
open Nom SepAlg Pool PoolTraces.History Sys.MarkRank
open scoped ProdAlg
noncomputable section
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)] [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {s t v : Pos S E} {e : Event E} {w : List (Event E)} {K : Finset A}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ, ∀ p ∈ sem φ, π • p ∈ sem (π • φ))

include he hs in
theorem includes_perm {π : FinPerm A} (named : E.Named K) (fix : ∀ a ∈ K, π a = a)
    (pins : Anchors K w) : Includes M sem E s w (stSmul π s) w :=
  fun _ p => ⟨_, rename_path he hs named fix p pins, below_of_sim (sys_smul he hs named fix) rfl⟩

include hw he hs in
theorem includes_reservation (pins : Anchors K w) (kn : Known E s.1 s.2.1 s.2.2)
    (eq : t.2 = s.2) (cap : t.1 ∩ K ⊆ s.1) : Includes M sem E s w t w := by
  intro y path
  let H := s.1 ∪ K
  let G := t.1 \ s.1
  have dis : Disjoint (y.1 \ H) H := Finset.disjoint_left.mpr fun _ a => (Finset.mem_sdiff.mp a).2
  obtain ⟨π, fix, apart⟩ := exists_fresh_perm (y.1 \ H) H G dis
  have keep : ∀ a ∈ s.1, π a = a := fun a ha => fix a (Finset.mem_union_left _ ha)
  have same : stSmul π s = s := by
    exact Prod.ext (FinPerm.map_eq_of_fixes keep) (Prod.ext (kn.pool π keep) (kn.state π keep))
  have pp := rename_path he hs (kn.env.mono Finset.subset_union_left) fix path
    (pins.mono Finset.subset_union_right)
  rw [same] at pp
  have outside : Disjoint G (stSmul π y).1 := by
    refine Finset.disjoint_left.mpr fun b hb hc => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hc
    by_cases h : a ∈ H
    · change π a ∈ G at hb
      rw [fix a h] at hb
      obtain ⟨g, notIn⟩ := Finset.mem_sdiff.mp hb
      rcases Finset.mem_union.mp h with given | word
      · exact notIn given
      exact notIn (cap (Finset.mem_inter.mpr ⟨g, word⟩))
    exact Finset.disjoint_left.mp apart (Finset.mem_map.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, h⟩, rfl⟩) hb
  have sub : t.1 ⊆ (addNames s G).1 := by
    intro a m
    by_cases inS : a ∈ s.1
    · exact Finset.mem_union_left _ inS
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨m, inS⟩)
  obtain ⟨V, _, tr⟩ := shrink_path (extend_path kn.env pp outside) sub
  change Along M sem E w (t.1, s.2) (V, (stSmul π y).2) at tr
  rw [← eq] at tr
  refine ⟨_, tr, fun k hp => ?_⟩
  have named := Known.reach hw (forgetting pp) kn
  have moved := below_of_sim (sys_smul he hs kn.env keep) (x := y) rfl k hp
  exact UniformSwap.ExactHistory.known_below hw he hs named V k moved

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem Includes.trans {r l : List (Event E)} (f : Includes M sem E s w t r) (g : Includes M sem E t r v l) :
    Includes M sem E s w v l := by
  intro x h
  obtain ⟨y, hy, xy⟩ := f x h
  obtain ⟨z, hz, yz⟩ := g y hy
  exact ⟨z, hz, fun k h => yz k (xy k h)⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem includes_total {l : List (Event E)} : Includes M sem E s w t l ∨ Includes M sem E t l s w := by
  by_cases ok : Includes M sem E s w t l
  · exact .inl ok
  unfold Includes at ok
  push Not at ok
  obtain ⟨z, hz, miss⟩ := ok
  exact .inr fun u hu => ⟨z, hz, (UniformSwap.ExactHistory.demand_total _ _ _).resolve_left (miss u hu)⟩
end
end SSA.LoopConversion.TotalRound.Proofs.RoundHistory.Residual
