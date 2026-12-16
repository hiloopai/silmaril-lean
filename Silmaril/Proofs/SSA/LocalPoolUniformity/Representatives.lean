module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Growth

/-! Recover the key, payload and residual frame from any fresh representative. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open SSA Nom SepAlg SSA.Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {a : Arg} {w w' : World} {k : ℤ} {B : Finset ℤ} {i : ℕ} {v : Rank ⊕ ℤ} {n : Reg}

theorem keySupp {u : Credit} : k ∈ supp (𝔸 := ℤ) (ticket k u n) := by
  rw [suppLedger]
  exact FMap.dom_subset_supp _ (Finset.mem_singleton_self k)

theorem prevSupp {r : ℤ} : r ∈ supp (𝔸 := ℤ) (ticket k (i, .inr r) n) := by
  have h : Supports (↑(supp (𝔸 := ℤ) (ticket k (i, .inr r) n)) : Set ℤ) r := by
    intro π hp
    have he := supp_supports (𝔸 := ℤ) (ticket k (i, .inr r) n) π hp
    rw [renameTicket, hp k keySupp] at he
    have hf := congrArg (fun w : World => w.val.1.val k) he
    simp only [ticket, owner, FMap.val_single_self] at hf
    exact Sum.inr.inj (congrArg (fun x => x.val.2) (Option.some.inj hf))
  exact supp_subset h (by rw [supp_name]; exact Finset.mem_singleton_self _)

theorem suppRank {r : Rank} : supp (𝔸 := ℤ) (ticket k (i, .inl r) n) ⊆ {k} := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_singleton_self k)]
  rfl

theorem permitFix (hv : allowed a v) (π : FinPerm ℤ) (h : π • a = a) :
    π • v = v := by
  cases v with
  | inl _ => rfl
  | inr r =>
    have he : π • a = a := h
    rw [show a = .inr r from hv] at he
    exact congrArg Sum.inr (Sum.inr.inj he)

theorem suppTicket (hv : allowed a v) :
    supp (𝔸 := ℤ) (ticket k (i, v) n) ⊆ insert k (supp a) := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_insert_self _ _)]
  exact congrArg (fun u => ticket k (i, u) n)
    (permitFix hv π (supp_supports _ π (fun b hb => hp b (Finset.mem_insert_of_mem hb))))

theorem issueEq (ha : HasClock w) : machine.step (ask a) w = some (outcomes a w) := by
  classical
  exact ite_eq_left ha

theorem issueReady (h : machine.step (ask a) w ≠ none) : HasClock w := by
  classical
  by_contra hn
  exact h (ite_eq_right hn)

theorem act (hg : Growth k (i, v) w w') (hv : allowed a v)
    (ha : k ∉ supp a) (hw : k ∉ supp w) : machine.ActStep (ask a) w {k} k w' := by
  obtain ⟨g, hj, hj'⟩ := hg
  refine ⟨_, issueEq ⟨i, g, hj⟩, ⟨i, k, v, w', hv, ha, hw, ⟨g, hj, hj'⟩, rfl⟩, ?_,
    Finset.disjoint_singleton_left.2 hw⟩
  change {k} ⊆ supp (𝔸 := ℤ) (k, w')
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

theorem actInv (h : machine.ActStep (ask a) w B k w') :
    B = {k} ∧ ∃ i v, allowed a v ∧ Growth k (i, v) w w' := by
  obtain ⟨O, he, hm, hB, _⟩ := h
  rw [issueEq (issueReady (by rw [he]; simp))] at he
  cases he
  obtain ⟨j, l, u, z, hu, hl, hw, ⟨g, hj, hJ⟩, he⟩ := hm
  change B ⊆ supp (𝔸 := ℤ) (k, w') at hB
  change Res.mk B (k, w') = Res.mk {l} (l, z) at he
  obtain ⟨π, hp, hfix⟩ := Res.mk_eq_mk.1 he.symm
  dsimp only at hp hfix
  obtain ⟨hk, hz⟩ := Prod.mk.inj hp
  have hlk : π l = k := hk
  have hsl : l ∈ supp (𝔸 := ℤ) (l, z) := by simp [supp_prod, supp_name]
  have heB : B = {k} := by
    apply Finset.Subset.antisymm
    · intro r hr
      have hr' := hB hr
      rw [←hp] at hr'
      have hrr := supp_smul_subset hr'
      have h1 := (hfix _ hrr).2.2 (by simpa using hr)
      exact Finset.mem_singleton.2 (by simpa [hlk] using congrArg π (Finset.mem_singleton.1 h1))
    · rw [Finset.singleton_subset_iff, ←hlk]
      exact (hfix l hsl).2.1 (Finset.mem_singleton_self _)
  refine ⟨heB, j, u, hu, g, hj, ?_⟩
  have fix (r : ℤ) (hr : r ∈ supp z) (hne : r ≠ l) : π r = r :=
    (hfix r (by rw [supp_prod]; exact Finset.mem_union_right _ hr)).1
      (fun hh => hne (Finset.mem_singleton.1 hh))
  rw [oldNames hj] at hw
  have fw : π • g = g := supp_supports _ π (fun r hr => fix r
    (by rw [w1 _ _ _ hJ]; exact Finset.mem_union_right _ hr) (fun e => hw (e ▸ hr)))
  have fu : π • u = u := by
    cases u with
    | inl _ => rfl
    | inr b =>
      have hd : b ∈ supp a := by
        have hs : Supports (↑(supp (𝔸 := ℤ) a) : Set ℤ) b := by
          intro ρ hρ
          exact Sum.inr.inj (permitFix hu ρ (supp_supports _ ρ hρ))
        exact supp_subset hs (by simp [supp_name])
      exact congrArg Sum.inr (fix b
        (by rw [w1 _ _ _ hJ]; exact Finset.mem_union_left _ prevSupp) (fun e => hl (e ▸ hd)))
  have hj' := NomSepAlg.join_smul π hJ
  unfold issued at hj'
  rw [fw, hz, renameTicket, hlk, show π • (j, u) = (j, u) from congrArg (Prod.mk j) fu] at hj'
  exact hj'

end SSA.LocalPoolUniformity.Proofs
