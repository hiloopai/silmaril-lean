module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Representatives
import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/-! Locality, equivariance and no invention for the typed base machine. -/

public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {i : ℕ} {v : Rank ⊕ ℤ} {k : ℤ} {a : Arg} {w w' : World}

private theorem localIssue (a : Arg) : machine.LocalAct (ask a) where
  safe hh hj := by
    obtain ⟨i, e, he⟩ := issueReady hh
    obtain ⟨_, _, hr⟩ := join_assoc he hj
    rw [issueEq ⟨i, _, hr⟩]
    exact Option.some_ne_none _
  frame hh hj he hm hb _ hw := by
    obtain ⟨_, i, v, _, g, hc, hI⟩ := actInv ⟨_, he, hm, hb, hw⟩
    obtain ⟨_, _, h⟩ := issueReady hh
    obtain ⟨_, hf, he'⟩ := join_assoc h hj
    obtain ⟨_, rfl⟩ := clockUnique hc he'
    obtain ⟨_, _, hx⟩ := join_assoc (join_comm hf) (join_comm hI)
    exact ⟨_, join_comm hx⟩
  move hh hj he hm hb ha hw hf hj₂ hd := by
    obtain ⟨rfl, i, v, hv, g, hc, hI⟩ := actInv ⟨_, he, hm, hb, hw⟩
    obtain ⟨_, _, h⟩ := issueReady hh
    obtain ⟨_, hr, ht⟩ := join_assoc h hj
    obtain ⟨rfl, rfl⟩ := clockUnique ht hc
    obtain ⟨_, h', he'⟩ := join_assoc (join_comm hr) (join_comm hI)
    obtain rfl := join_cancel (join_comm he') hf
    obtain ⟨_, hr₂, ht₂⟩ := join_assoc h hj₂
    rw [w1 _ _ _ hj] at hw
    have hk := Finset.disjoint_singleton_left.1 (Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_union_right.1 hw).1, hd⟩)
    rw [←w1 _ _ _ hj₂] at hk
    obtain ⟨z, hz⟩ := grow ht₂ hk v
    obtain ⟨_, h'', hf'⟩ := join_assoc (join_comm hr₂) (join_comm hz)
    obtain rfl := join_func h'' h'
    rw [ActSig.supp_act] at ha
    obtain ⟨_, ho, hm, _⟩ := act ⟨_, ht₂, hz⟩ hv (Finset.disjoint_singleton_left.1 ha) hk
    exact ⟨z, _, join_comm hf', ho, hm⟩

theorem localActions (a : realSig.Act) : machine.LocalAct a := by
  obtain ⟨f, x⟩ := a
  cases f with
  | issue => exact localIssue x
  | wait =>
    exact ⟨fun _ _ => Option.some_ne_none _, fun { _ _ _ _ _ b } => b.elim,
      fun { _ _ _ _ _ b } => b.elim⟩
  | choose => exact scheduler.localAct

private theorem noInventIssue {o : Res ℤ (ℤ × World)} (ho : o ∈ outcomes a w) :
    supp (𝔸 := ℤ) o ⊆ supp a ∪ supp w := by
  obtain ⟨i, k, v, _, hv, _, _, g, _⟩ := ho
  obtain ⟨_, hj, hI⟩ := g
  subst o
  rw [Res.supp_mk, supp_prod, supp_name, w1 _ _ _ hI, oldNames hj]
  intro r hr
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
  rcases Finset.mem_union.1 hr with h | h
  · exact (hn h).elim
  rcases Finset.mem_union.1 h with h | h
  · exact Finset.mem_union_left _ ((Finset.mem_insert.1 (suppTicket hv h)).resolve_left
      (fun e => hn (Finset.mem_singleton.2 e)))
  · exact Finset.mem_union_right _ h

theorem noInvent : machine.NoInvent := by
  rintro ⟨f, a⟩ w O he o ho
  cases f with
  | issue =>
    change Arg at a
    change machine.step (ask a) w = some O at he
    erw [issueEq (issueReady (he ▸ Option.some_ne_none _))] at he
    cases he
    rw [ActSig.supp_act]
    exact noInventIssue ho
  | wait => cases he; exact ho.elim
  | choose =>
    cases he
    rcases ho with rfl | rfl <;> apply supp_subset <;> intro π hp <;>
      erw [Res.smul_mk, Finset.map_empty] <;>
      exact congrArg (Res.mk ∅)
        (Prod.ext rfl (supp_supports w π (fun b h => hp b (Finset.mem_union_right _ h))))

private theorem clockSmul (π : FinPerm ℤ) (hc : HasClock w) : HasClock (π • w) := by
  obtain ⟨i, _, h⟩ := hc
  have h' := NomSepAlg.join_smul π h
  rw [renameClock] at h'
  exact ⟨_, _, h'⟩

private theorem renameOutcome (π : FinPerm ℤ) {o : Res ℤ (ℤ × World)} (ho : o ∈ outcomes a w) :
    π • o ∈ outcomes (π • a) (π • w) := by
  obtain ⟨j, l, u, z, hu, ha, hw, ⟨g, hc, hj⟩, rfl⟩ := ho
  refine ⟨j, π l, π • u, π • z, ?_, ?_, ?_, ?_, ?_⟩
  · cases u with
    | inl _ => trivial
    | inr b => exact congrArg (fun v : Arg => π • v) hu
  · exact fun h => ha (by simpa using supp_smul_subset h)
  · exact fun h => hw (by simpa using supp_smul_subset h)
  · have h := NomSepAlg.join_smul π hj
    have h' := NomSepAlg.join_smul π hc
    rw [renameClock] at h'
    unfold issued at h
    rw [renameTicket] at h
    exact ⟨_, h', h⟩
  · rw [Res.smul_mk, Finset.map_singleton]
    rfl

theorem equivariant : machine.Equivariant := by
  rintro π ⟨f, a⟩ w
  cases f with
  | issue =>
    change Arg at a
    change machine.step (ask (π • (a : Arg))) (π • w) = (machine.step (ask a) w).map _
    by_cases h : HasClock w
    · rw [issueEq h, issueEq (clockSmul π h)]
      change some (outcomes (π • (a : Arg)) (π • w)) = some ((π • ·) '' outcomes a w)
      congr 1
      ext o
      constructor
      · intro h
        exact ⟨π⁻¹ • o, by simpa using renameOutcome π⁻¹ h, smul_inv_smul π o⟩
      · rintro ⟨_, h, rfl⟩
        exact renameOutcome π h
    have hn : ¬ HasClock (π • w) := fun h' => h (by simpa using clockSmul π⁻¹ h')
    simp [machine, h, hn]
  | wait =>
    change some ∅ = some ((π • ·) '' (∅ : Set (Res ℤ (PEmpty × World))))
    rw [Set.image_empty]
  | choose =>
    change some {Res.mk ∅ (Sum.inl (), π • w), Res.mk ∅ (Sum.inr (), π • w)} =
      some ((π • ·) '' ({Res.mk ∅ (Sum.inl (), w), Res.mk ∅ (Sum.inr (), w)} :
        Set (Res ℤ ((Unit ⊕ Unit) × World))))
    rw [Set.image_insert_eq, Set.image_singleton, Res.smul_mk, Res.smul_mk, Finset.map_empty]
    rfl

end SSA.LocalPoolUniformity.Proofs
