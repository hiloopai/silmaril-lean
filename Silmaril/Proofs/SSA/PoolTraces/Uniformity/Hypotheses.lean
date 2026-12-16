module

public import Silmaril.Proofs.SSA.PoolTraces.Uniformity.Steps

/-! The support hypotheses and the distinction between persistent and local actions. -/

public section

namespace SSA.Pool.PoolTraces.Uniformity.Proofs

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

theorem entriesSupported (X : Type) [Nominal ℤ X] (s : Set ℤ) : Supports s (entries X) := by
  apply supports_set
  intro π _ e he
  change π • e.2.1 = emp
  rw [show e.2.1 = emp from he, NomSepAlg.smul_emp]

theorem dropsNames (s : Finset ℤ) :
    ∃ (x : ℕ × ℤ) (p : Share), (x, p) ∈ entries _ ∧
      ¬ supp x ⊆ s ∪ supp (forgetKey x) ∪ supp p := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
  refine ⟨(0, a), emp, rfl, fun h => ?_⟩
  have he : supp (𝔸 := ℤ) (0 : ℕ) ⊆ ∅ := supp_subset (fun _ _ => rfl)
  have hx : a ∈ supp (𝔸 := ℤ) ((0 : ℕ), a) := by simp [supp_prod, supp_name]
  have hm := h hx
  simp only [forgetKey, supp_emp, Finset.union_empty, Finset.mem_union] at hm
  exact Finset.notMem_empty a (he (hm.resolve_left ha))

/-- A leaf at index zero forbids adding any cell at index one. -/
theorem notLocal : ¬ machine.LocalAct ⟨some 1, .inl ()⟩ := by
  intro h
  let a : sig.Act := ⟨some 1, .inl ()⟩
  let v := ticket 1 (1, .inl .leaf)
  let g := ticket 0 (0, .inl .leaf)
  have ha : (1 : ℤ) ∉ supp a := fun hx =>
    Finset.notMem_empty _ (supp_subset (t := ∅) (fun _ _ => rfl) hx)
  have hg : (1 : ℤ) ∉ supp g := fun hx => by simpa using suppRank hx
  obtain ⟨_, he, hm, hb, hd⟩ := act (a := a) (join_emp v) rfl trivial ha (by simp [supp_emp])
  obtain ⟨z, _, hj, _⟩ := h.move (by simp [machine]) (join_emp emp) he hm hb
    (Finset.disjoint_singleton_left.2 ha) hd (join_emp v) (join_comm (join_emp g))
    (Finset.disjoint_singleton_left.2 hg)
  exact z.property 0 1 0 _ _ (ticketIn (join_comm hj)) (ticketIn hj)

end SSA.Pool.PoolTraces.Uniformity.Proofs
