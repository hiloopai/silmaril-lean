module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Descent

/-! A chain of private keys enables an actual infinite run. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

theorem linkedFix (i : ℕ) (k : ℤ) :
    Tree.dagger linked (i, k) = issue i (.inr k) (fun a => Tree.dagger linked (i + 1, a)) := by
  rw [Tree.dagger_fix, linked, bindIssue]
  simp only [Tree.ret_bind, Sum.elim_inr]

private def Chain (w : World) (i : ℕ) (k : ℤ) : Prop :=
  ∀ a j v, w.val.val a = some ⟨(j, v)⟩ → j < i ∧ (j + 1 = i → a = k ∧ ∃ r, v = .inr r)

private theorem extendChain {w : World} {i : ℕ} {k l : ℤ} (h : Chain w i k) (hl : l ∉ w.val.dom) :
    ∃ w', Join (ticket l (i, .inr k)) w w' ∧ Chain w' (i + 1) l := by
  let m := w.val.insert l ⟨(i, .inr k)⟩
  have hm : Valid m := by
    intro a b j u v ha hb
    unfold m at ha hb
    by_cases hb' : b = l
    · subst b
      rw [FMap.val_insert_self] at hb
      obtain ⟨he, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj hb))
      by_cases ha' : a = l
      · subst a
        rw [FMap.val_insert_self] at ha
        have he' := (Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))).1
        omega
      rw [FMap.val_insert_of_ne _ ha'] at ha
      obtain ⟨rfl, _, rfl⟩ := (h _ _ _ ha).2 he.symm
      rfl
    rw [FMap.val_insert_of_ne _ hb'] at hb
    by_cases ha' : a = l
    · subst a
      rw [FMap.val_insert_self] at ha
      have he' := (Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))).1
      have he := (h _ _ _ hb).1
      omega
    rw [FMap.val_insert_of_ne _ ha'] at ha
    exact w.property _ _ _ _ _ ha hb
  refine ⟨⟨m, hm⟩, join_comm (FMap.join_single_of_not_mem hl), ?_⟩
  intro a j v ha
  change (w.val.insert l _).val a = _ at ha
  by_cases he : a = l
  · subst a
    rw [FMap.val_insert_self] at ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Excl.mk.inj (Option.some.inj ha))
    exact ⟨Nat.lt_succ_self _, fun _ => ⟨rfl, _, rfl⟩⟩
  rw [FMap.val_insert_of_ne _ he] at ha
  have := (h _ _ _ ha).1
  exact ⟨by omega, fun _ => by omega⟩

private theorem possiblePark {s : State still} {k v c p z} (h : Active s.2.1 0 (park k c) p)
    (hp : p.1 = ticket k v) (hf : FitsAt sem s.2.1 emp z) :
    ∃ (s' : State still) (pp z' : Share), closed.step s s' ∧ Active s'.2.1 0 c pp ∧ pp.1 = emp ∧
      FitsAt sem s'.2.1 emp z' ∧ z'.1 = z.1 := by
  obtain ⟨D, σ, q⟩ := s
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ σ.pool.dom ∪ σ.out.dom ∪ σ.th.dom ∪ z.2.2.2.dom ∪ p.2.1.dom)
  simp only [Finset.mem_union, not_or] at hb
  obtain ⟨⟨⟨⟨⟨⟨hd, hu⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := hb
  have hj := join_hdl_of_not_mem (z := parentPart p) (0 : ℤ) h₅
  have hs := parkStep h hp hf h₁ h₂ (FMap.not_mem_dom_iff.1 h₃) h₄ hj
  obtain ⟨_, _, z', _, _, _, _, _, _, _, _, hf', he⟩ := parkInv h hp hf hs
  exact ⟨_, _, z', .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu])),
    h.spawn _ _, emptyParent hj, hf', he⟩

private def Running (s : State still) : Prop :=
  ∃ i k p z, Active s.2.1 0 (Tree.dagger linked (i, k)) p ∧ p.1 = emp ∧
    FitsAt sem s.2.1 emp z ∧ Chain z.1 i k

private theorem advance {s : State still} (h : Running s) :
    ∃ u v, closed.step s u ∧ closed.step u v ∧ Running v := by
  obtain ⟨D, σ, q⟩ := s
  obtain ⟨i, k, p, z, h, he, hf, hC⟩ := h
  rw [linkedFix] at h
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset
    ((D ∪ supp z.1) ∪ supp (𝔸 := ℤ) (⟨some i, .inr k⟩ : sig.Act) ∪ z.1.val.dom)
  simp only [Finset.mem_union, not_or] at hl
  obtain ⟨⟨⟨hd, hu⟩, ha⟩, hm⟩ := hl
  obtain ⟨w, hj, hnew⟩ := extendChain hC hm
  have hs := issueStep h he hf (v := .inr k) rfl ha hu hj
  let u : State still := (D ∪ (supp z.1 ∪ supp (l, w)) ∪ supp z.1,
    σ.setThr 0 (park l (Tree.dagger linked (i + 1, l))) (ticket l (i, .inr k), p.2), q)
  have hstep : closed.step (D, σ, q) u :=
    .mk hf hs (Finset.disjoint_singleton_left.2 (by simp [hd, hu]))
  obtain ⟨v, pp, z', hp, h', he', hf', hw⟩ := possiblePark (s := u) (h.set _ _) rfl (fitsIssue h he hf hj)
  exact ⟨u, v, hstep, hp, _, _, _, _, h', he', hf', hw.symm ▸ hnew⟩

theorem linkedDiv :
    DivAt machine sem still {0} (Cfg.one Tbl.nil 0 (Tree.dagger linked (0, 0)) emp none) .unit .unit := by
  refine ⟨_, _, .refl _, fun s => Running s ∨ ∃ v, closed.step s v ∧ Running v, Or.inl ?_, ?_⟩
  · exact ⟨0, 0, emp, emp, Active.one, rfl, fitsAt_closed (join_emp emp), fun _ _ _ h => by cases h⟩
  · rintro s (h | ⟨v, hv, h⟩)
    · obtain ⟨u, v, hu, hv, h⟩ := advance h
      exact Or.inr ⟨u, hu, Or.inr ⟨v, hv, h⟩⟩
    · exact Or.inr ⟨v, hv, Or.inl h⟩

theorem notLe : ¬ Pool.Le machine sem {0} (Tree.dagger linked (0, 0)) (Tree.dagger ranked 0) emp := by
  intro h
  have he : supp (𝔸 := ℤ) (emp : Share) ⊆ {0} := by simp [supp_emp]
  exact rankedNoDiv (h.shows.divAt still _ _ _ _ _ subset_rfl
    (start_still he (Finset.mem_singleton_self _) he) (fun _ => rfl)
    ⟨_, fitsAt_closed (join_emp emp)⟩ _ linkedDiv)

end SSA.Pool.PoolTraces.Uniformity.Proofs
