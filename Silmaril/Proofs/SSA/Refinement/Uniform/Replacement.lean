module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Steps

/-!
# A private link can be replaced throughout a checked prefix

Adapted from Silmaril’s `PoolTraces.Uniformity` for the local writer.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

def Bounds (r : Rank) (w : World) : Prop :=
  ∀ k i b, w.val.1.val k = some ⟨(i, .inl b)⟩ → b.child r

theorem changeLink {k l : ℤ} {i n : ℕ} {w z : World} {r : Rank}
    (hj : Join (bundle k (i, .inr l) n) w z) (hk : k ∉ supp (𝔸 := ℤ) w) (hr : Bounds r z) :
    ∃ z', Join (bundle k (i, .inl r) n) w z' := by
  rw [supp_world] at hk
  have hd : k ∉ w.val.1.dom := fun h => hk (FMap.dom_subset_supp _ h)
  let l' := w.val.1.insert k (Excl.mk ((i, .inl r) : Credit))
  have hkey : z.val.1.val k = some ⟨(i, .inr l)⟩ :=
    extendsMap hj.1 (FMap.val_single_self _ _)
  suffices valid : Checked (l', z.val.2) from
    ⟨⟨_, valid⟩, join_comm (FMap.join_single_of_not_mem hd), hj.2⟩
  refine ⟨z.property.1, ?_⟩
  intro a b j u v lt ha hb
  dsimp only [l'] at ha hb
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
    have hb' := extendsMap (join_comm hj.1) hb
    cases v with
    | inl x => exact hr _ _ _ hb'
    | inr prev =>
      have hp : prev = k := z.property.2 _ _ _ _ _ lt hkey hb'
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
    have hh := z.property.2 _ _ _ _ _ lt (extendsMap (join_comm hj.1) ha) hkey
    cases u with
    | inl _ => cases hh
    | inr _ => trivial
  rw [FMap.val_insert_of_ne _ he] at hb
  exact z.property.2 _ _ _ _ _ lt (extendsMap (join_comm hj.1) ha) (extendsMap (join_comm hj.1) hb)

abbrev Output := Unit ⊕ Unit
abbrev St := States (X := Output)
abbrev Obs := Pool.Env ℤ World ℤ Output
abbrev ConfigO := Config Output

def Bounded (r : Rank) {E : Obs} (s : St E) : Prop :=
  ∀ z, FitsAt sem s.2.1 (E.part s.2.2) z → Bounds r z.1

noncomputable def clean (σ : ConfigO) (t : ℤ) (p : Share) :=
  σ.setThr t ⊥ (emp, p.2)

noncomputable def patched (σ : ConfigO) (t : ℤ) (c : Code Output) (p : Share)
    (k : ℤ) (i : ℕ) (r : Rank) :=
  σ.setThr t c (bundle k (i, .inl r) (count p), p.2)

variable {E : Obs} [MulAction (FinPerm ℤ) E.Q] {q : E.Q} {D : Finset ℤ}
    {σ : ConfigO} {c : Code Output} {t k l : ℤ} {p z : Share} {i : ℕ} {r : Rank}

/-- Erasing the owner's code and cell removes the private name from the
support of the configuration and the environment. -/
structure Private (E : Obs) [MulAction (FinPerm ℤ) E.Q] (D : Finset ℤ)
    (σ : ConfigO) (q : E.Q) (t : ℤ) (c : Code Output) (p : Share) (k l : ℤ) (i : ℕ) : Prop where
  here : σ.pool.val t = some (c, p)
  held : p.1 = bundle k (i, .inr l) (count p)
  key : k ∈ D
  prev : l ∈ D
  zero : 0 ∈ D.erase k
  known : Known E (D.erase k) (clean σ t p) q

theorem suppBundle (k v n) :
    supp (𝔸 := ℤ) (bundle k v n) = supp (ticket k v) := by
  rw [supp_world, supp_world]
  rfl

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
  have hJ : Join (bundle k (i, .inr l) (count p)) e.1 z.1 := h.held ▸ hj.1
  obtain ⟨w, hw⟩ := changeLink hJ hk hr
  have hsmall := hfree.trans (Finset.erase_subset k D)
  refine ⟨w, (fitsAt_base hf h.here he hj hw _).2, ?_, ?_⟩
  · rw [w1 _ _ _ hJ, suppBundle]
    exact Finset.union_subset (suppLink.trans (Finset.insert_subset h.key
      (Finset.singleton_subset_iff.2 h.prev))) hsmall
  · rw [w1 _ _ _ hw, suppBundle]
    exact Finset.union_subset (suppRank.trans (Finset.singleton_subset_iff.2 h.key)) hsmall

end Proofs

end SSA.Refinement.Uniform
