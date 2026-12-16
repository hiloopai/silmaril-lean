module

public import Silmaril.SSA.PoolTraces.Uniformity.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! Allocation uses the source's restriction quotient. Characterize all
fresh representatives and check the machine laws. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

theorem w1 : NomSepAlg.W1 ℤ World := validInv.w1 FMap.w1

theorem renameTicket (π : FinPerm ℤ) (k : ℤ) (v : Credit) :
    π • ticket k v = ticket (π k) (π • v) :=
  Subtype.ext (FMap.smul_single π k (Excl.mk v))

theorem equivSem (π : FinPerm ℤ) (k : ℤ) (p : Share) (h : p ∈ sem k) :
    π • p ∈ sem (π • k) := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨_, Prod.ext (renameTicket π k v) (NomSepAlg.smul_emp π)⟩

theorem precise (k : ℤ) : Precise sem k := by
  rintro _ _ _ ⟨v, rfl⟩ ⟨u, rfl⟩ ⟨_, hj⟩ ⟨_, hh⟩
  have hv := extendsMap (join_comm hj).1 (FMap.val_single_self k (Excl.mk v))
  have hu := extendsMap (join_comm hh).1 (FMap.val_single_self k (Excl.mk u))
  have he := Excl.mk.inj (Option.some.inj (hv.symm.trans hu))
  rw [he]

variable {a : sig.Act} {w w' : World} {k : ℤ} {B : Finset ℤ} {i : ℕ} {v : Rank ⊕ ℤ}

theorem keySupp {u : Credit} : k ∈ supp (𝔸 := ℤ) (ticket k u) := by
  rw [validInv.supp_val]
  exact FMap.dom_subset_supp _ (Finset.mem_singleton_self k)

theorem prevSupp {r : ℤ} : r ∈ supp (𝔸 := ℤ) (ticket k (i, .inr r)) := by
  have h : Supports (↑(supp (𝔸 := ℤ) (ticket k (i, .inr r))) : Set ℤ) r := by
    intro π hp
    have he := supp_supports (𝔸 := ℤ) (ticket k (i, .inr r)) π hp
    rw [renameTicket, hp k keySupp] at he
    have hf := congrArg (fun w : World => w.val.val k) he
    simp only [ticket, FMap.val_single_self] at hf
    exact Sum.inr.inj (congrArg (fun x => x.val.2) (Option.some.inj hf))
  exact supp_subset h (by rw [supp_name]; exact Finset.mem_singleton_self _)

theorem suppRank {r : Rank} : supp (𝔸 := ℤ) (ticket k (i, .inl r)) ⊆ {k} := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_singleton_self k)]
  rfl

theorem permitFix (hv : allowed a.arg v) (π : FinPerm ℤ) (h : π • a = a) :
    π • v = v := by
  cases v with
  | inl _ => rfl
  | inr r =>
    have he : π • a.arg = a.arg := congrArg (fun a : sig.Act => a.arg) h
    rw [show a.arg = .inr r from hv] at he
    exact congrArg Sum.inr (Sum.inr.inj he)

theorem suppTicket (hv : allowed a.arg v) :
    supp (𝔸 := ℤ) (ticket k (i, v)) ⊆ insert k (supp a) := by
  apply supp_subset
  intro π hp
  rw [renameTicket, hp k (Finset.mem_insert_self _ _)]
  exact congrArg (fun u => ticket k (i, u))
    (permitFix hv π (supp_supports _ π (fun b hb => hp b (Finset.mem_insert_of_mem hb))))

theorem noInvent : machine.NoInvent := by
  rintro a w _ he o ho
  cases he
  obtain ⟨i, k, v, w', _, hv, _, _, hj, rfl⟩ := ho
  rw [Res.supp_mk, supp_prod, supp_name, w1 _ _ _ hj]
  intro r hr
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp hr
  rcases Finset.mem_union.1 hr with h | h
  · exact (hn h).elim
  rcases Finset.mem_union.1 h with h | h
  · exact Finset.mem_union_left _ ((Finset.mem_insert.1 (suppTicket hv h)).resolve_left
      (fun e => hn (Finset.mem_singleton.2 e)))
  · exact Finset.mem_union_right _ h

theorem act (hj : Join (ticket k (i, v)) w w') (h : a.kind = some i) (hv : allowed a.arg v)
    (ha : k ∉ supp a) (hw : k ∉ supp w) : machine.ActStep a w {k} k w' := by
  refine ⟨_, rfl, ⟨i, k, v, w', h, hv, ha, hw, hj, rfl⟩, ?_, Finset.disjoint_singleton_left.2 hw⟩
  rw [supp_prod, supp_name]
  exact Finset.subset_union_left

theorem actInv (h : machine.ActStep a w B k w') :
    B = {k} ∧ ∃ i v, a.kind = some i ∧ allowed a.arg v ∧ Join (ticket k (i, v)) w w' := by
  obtain ⟨O, he, hm, hB, _⟩ := h
  cases he
  obtain ⟨j, l, u, z, hj, hu, hl, hw, hJ, he⟩ := hm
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
  refine ⟨heB, j, u, hj, hu, ?_⟩
  have fix (r : ℤ) (hr : r ∈ supp z) (hne : r ≠ l) : π r = r :=
    (hfix r (by rw [supp_prod]; exact Finset.mem_union_right _ hr)).1
      (fun hh => hne (Finset.mem_singleton.1 hh))
  have fw : π • w = w := supp_supports _ π (fun r hr => fix r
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
  rw [fw, hz, renameTicket, hlk, show π • (j, u) = (j, u) from congrArg (Prod.mk j) fu] at hj'
  exact hj'

theorem persistent (a : sig.Act) : machine.PersAct a where
  safe _ _ := by simp [machine]
  frame _ hj he hm hb _ hw := by
    obtain ⟨_, _, _, _, _, hJ⟩ := actInv ⟨_, he, hm, hb, hw⟩
    obtain ⟨r, _, hr⟩ := join_assoc (join_comm hj) (join_comm hJ)
    exact ⟨r, join_comm hr⟩
  move _ hj he hm hb ha hw hf hj₂ hf₂ hd := by
    obtain ⟨rfl, _, _, h, hv, hJ⟩ := actInv ⟨_, he, hm, hb, hw⟩
    obtain ⟨r, hr, hr'⟩ := join_assoc (join_comm hj) (join_comm hJ)
    obtain rfl := join_cancel (join_comm hr') hf
    obtain ⟨_, hg, hz⟩ := join_assoc (join_comm hr) hf₂
    obtain rfl := join_func hg hj₂
    rw [w1 _ _ _ hj] at hw
    obtain ⟨O, hO, hres, _⟩ := act hz h hv (Finset.disjoint_singleton_left.1 ha)
      (by rw [w1 _ _ _ hj₂]; exact Finset.disjoint_singleton_left.1
            (Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.1 hw).1, hd⟩))
    exact ⟨O, hO, hres⟩

private def outcomes (a : sig.Act) (w : World) : Set (Res ℤ (ℤ × World)) :=
  (machine.step a w).getD ∅

private theorem renameOutcome (π : FinPerm ℤ) {o : Res ℤ (ℤ × World)} (ho : o ∈ outcomes a w) :
    π • o ∈ outcomes (π • a) (π • w) := by
  obtain ⟨j, l, u, z, he, hu, ha, hw, hj, rfl⟩ := ho
  refine ⟨j, π l, π • u, π • z, he, ?_, ?_, ?_, ?_, ?_⟩
  · cases u with
    | inl _ => trivial
    | inr b => exact congrArg (fun v : Unit ⊕ ℤ => π • v) hu
  · exact fun h => ha (by simpa using supp_smul_subset h)
  · exact fun h => hw (by simpa using supp_smul_subset h)
  · have h := NomSepAlg.join_smul π hj
    rw [renameTicket] at h
    exact h
  · rw [Res.smul_mk, Finset.map_singleton]
    rfl

theorem equivariant : machine.Equivariant := by
  intro π a w
  change some (outcomes (π • a) (π • w)) = some ((π • ·) '' outcomes a w)
  congr 1
  ext o
  constructor
  · intro h
    exact ⟨π⁻¹ • o, by simpa using renameOutcome π⁻¹ h, smul_inv_smul π o⟩
  · rintro ⟨_, h, rfl⟩
    exact renameOutcome π h

end SSA.Pool.PoolTraces.Uniformity.Proofs
