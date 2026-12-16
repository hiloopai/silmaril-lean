module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Steps

/-! Replace a link by a rank while its key is private. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

def Bounds (r : Rank) (w : World) : Prop :=
  ∀ k i b, w.val.val k = some ⟨(i, .inl b)⟩ → b.child r

theorem changeLink {k l : ℤ} {i : ℕ} {w z : World} {r : Rank}
    (hj : Join (ticket k (i, .inr l)) w z) (hk : k ∉ supp (𝔸 := ℤ) w) (hr : Bounds r z) :
    ∃ z', Join (ticket k (i, .inl r)) w z' := by
  rw [validInv.supp_val] at hk
  apply newTicket (fun h => hk (FMap.dom_subset_supp _ h))
  intro a b j u v ha hb
  by_cases he : a = k
  · subst a
    rw [FMap.val_insert_self] at ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))
    by_cases he : b = k
    · subst b
      rw [FMap.val_insert_self] at hb
      have h := (Prod.mk.inj (Excl.mk.inj (Option.some.inj hb))).1
      omega
    rw [FMap.val_insert_of_ne _ he] at hb
    have hb' := extendsMap (join_comm hj) hb
    cases v with
    | inl x => exact hr _ _ _ hb'
    | inr prev =>
      have hp : prev = k := z.property _ _ _ _ _ (ticketIn hj) hb'
      subst prev
      exfalso
      apply hk
      apply FMap.supp_val_subset hb
      rw [Excl.supp_mk, supp_prod, supp_inr, supp_name]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  rw [FMap.val_insert_of_ne _ he] at ha
  by_cases he : b = k
  · subst b
    rw [FMap.val_insert_self] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj hb))
    have hh := z.property _ _ _ _ _ (extendsMap (join_comm hj) ha) (ticketIn hj)
    cases u with
    | inl _ => cases hh
    | inr _ => trivial
  rw [FMap.val_insert_of_ne _ he] at hb
  exact w.property _ _ _ _ _ ha hb

abbrev Output := Unit ⊕ ℕ
abbrev St := State (X := Output)
abbrev Obs := Env ℤ World ℤ Output
abbrev ConfigO := Config Output

def Bounded (r : Rank) {E : Obs} (s : St E) : Prop :=
  ∀ z, FitsAt sem s.2.1 (E.part s.2.2) z → Bounds r z.1

noncomputable def clean (σ : ConfigO) (t : ℤ) (p : Share) :=
  σ.setThr t waiting (parentPart p)

noncomputable def patched (σ : ConfigO) (t : ℤ) (c : Code Output) (p : Share)
    (k : ℤ) (i : ℕ) (r : Rank) :=
  σ.setThr t c (ticket k (i, .inl r), p.2)

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {q : E.Q} {D : Finset ℤ}
    {σ : ConfigO} {c : Code Output} {t k l : ℤ} {p z : Share} {i : ℕ} {r : Rank}

/-- Erasing the owner's code and cell removes the private name from the
support of the configuration and the environment. -/
structure Private (E : Obs) [MulAction (FinPerm ℤ) E.Q] (D : Finset ℤ)
    (σ : ConfigO) (q : E.Q) (t : ℤ) (c : Code Output) (p : Share) (k l : ℤ) (i : ℕ) : Prop where
  here : σ.pool.val t = some (c, p)
  held : p.1 = ticket k (i, .inr l)
  key : k ∈ D
  prev : l ∈ D
  zero : 0 ∈ D.erase k
  known : Known E (D.erase k) (clean σ t p) q

theorem suppLink : supp (𝔸 := ℤ) (ticket k (i, .inr l)) ⊆ {k, l} := by
  apply supp_subset
  intro π h
  rw [renameTicket, h k (by simp)]
  exact congrArg (fun v => ticket k (i, .inr v)) (h l (by simp))

theorem Private.fit (h : Private E D σ q t c p k l i)
    (hf : FitsAt sem σ (E.part q) z) (hr : Bounds r z.1) :
    ∃ w, FitsAt sem (patched σ t c p k i r) (E.part q) (w, z.2) ∧
      supp (𝔸 := ℤ) z.1 ⊆ D ∧ supp (𝔸 := ℤ) w ⊆ D := by
  obtain ⟨e, he, hj⟩ := frameAt hf h.here
  have hclean : FitsAt sem (clean σ t p) (E.part q) (e.1, z.2) :=
    (fitsAt_base hf h.here he hj (join_comm (join_emp _)) _).2
  have hfree := h.known.supp_whole hclean
  have hk : k ∉ supp (𝔸 := ℤ) e.1 := fun hh => (Finset.mem_erase.1 (hfree hh)).1 rfl
  have hJ := h.held ▸ hj.1
  obtain ⟨w, hw⟩ := changeLink hJ hk hr
  have hsmall := hfree.trans (Finset.erase_subset k D)
  refine ⟨w, (fitsAt_base hf h.here he hj hw _).2, ?_, ?_⟩
  · rw [w1 _ _ _ hJ]
    exact Finset.union_subset (suppLink.trans (Finset.insert_subset h.key
      (Finset.singleton_subset_iff.2 h.prev))) hsmall
  · rw [w1 _ _ _ hw]
    exact Finset.union_subset (suppRank.trans (Finset.singleton_subset_iff.2 h.key)) hsmall

end SSA.Pool.PoolTraces.Uniformity.Proofs
