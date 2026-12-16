module

public import Silmaril.SSA.ConcurrentAudit.Witness.Defs

/-! A fresh lock can alias a hidden heap name in the weakened test.
New proofs for Neel Krishnaswami's concurrent §5.12. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Witness.Proofs

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

private theorem names (a : A) :
    supp (𝔸 := A) ((PUnit.unit, a) : (model A).env [.base .lck]) = {a} := by
  rw [supp_prod, supp_punit, supp_name, Finset.empty_union]

theorem visible : envOnly A (exit A).wk (term A).wk (pre A) := by
  rintro ⟨⟨⟩, a⟩ q mem D hd
  have sub : supp (𝔸 := A) q.1.1 ⊆ D := mem.trans hd
  have sc := supports_mono hd (((term A).wk (A := (.base .lck : sig.Ty))).supports_den ((), a))
  rw [CTm.den_wk, ConcurrentCompleteness.den_region] at sc ⊢
  refine Machine.safeD_newlock sc (thr_precise _) (pR := emp) rfl (join_comm (join_emp _)) ?_
  intro ℓ hl p j
  have eq : p.1 = q.1.1 := join_func j.1 (join_emp _)
  refine Machine.safeD_ret (supports_ret_of ?_) ?_
  · simp [supp_name]
  · rw [postD_wk]
    refine ⟨∅, ?_⟩
    change Disjoint (supp (𝔸 := A) p.1) (supp ((PUnit.unit, ℓ) : (model A).env [.base .lck]))
    rw [eq, names, Finset.disjoint_singleton_right]
    exact fun h => hl (sub h)

theorem hidden : ¬ envOnly A (exit A) (term A) (pre A).ex := by
  intro all
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let q : LPart A (Heap A) (thr A).Fml := ((Heap.single a (.num 0), emp), Obs.none)
  have heap : supp (𝔸 := A) q.1.1 = {a} := by simp [q, Heap.supp_single, Val.supp_num]
  have mem : q ∈ (pre A).ex.sat PUnit.unit := by
    refine ⟨a, ?_⟩
    change supp (𝔸 := A) q.1.1 ⊆ supp ((PUnit.unit, a) : (model A).env [.base .lck])
    rw [names, heap]
  have hs := all PUnit.unit q mem ∅ (by rw [supp_punit])
  rw [ConcurrentCompleteness.den_region] at hs
  obtain ⟨_, pR, p, rfl, j, safe⟩ := (Machine.SafeD.unfold hs).newlock _ _ rfl
  have same : p = q.1 := (join_func j (join_comm (join_emp p))).symm
  subst p
  have outside : a ∉ q.1.2.2.1.dom := by
    change a ∉ (∅ : Finset A)
    simp
  have hret := safe a (by simp) _ (join_cell_of_not_mem _ outside)
  obtain ⟨_, no⟩ := (Machine.SafeD.unfold hret).ret _ rfl
  change Disjoint (supp (𝔸 := A) q.1.1) (supp ((PUnit.unit, a) : (model A).env [.base .lck])) at no
  rw [heap, names, Finset.disjoint_singleton_right] at no
  exact no (Finset.mem_singleton_self _)

end SSA.ConcurrentAudit.Witness.Proofs
