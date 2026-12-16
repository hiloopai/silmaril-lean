module

public import Silmaril.Proofs.SSA.BasePreservation.IsolatedCell.Detect

/-! An isolated allocation passes the producer comparison for every number
stored in it despite failing the observable-exit test at every extra address. -/

public section
namespace SSA.BasePreservation.IsolatedCell.Proofs
open Nom Ref SSA.Std BaseStructure Standard Escape ProtectedNames SepAlg

open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

private theorem cell (γ : (model N).env []) (a : N) (u : (model N).ty .unit) :
    Heap.single a (.num k) ∈ (allocateOnly N k).Q.sat ((γ, a), u) := by
  change Heap.single a (.num k) = Heap.single a ((model N).val (numT k) γ)
  rw [val_numT]

theorem allocation_live : ProducerTest.Escaping (allocateOnly N k) := by
  refine ⟨⟨(), emp, rfl⟩, fun γ _ y a w _ h => ?_⟩
  rw [(allocateOnly N k).uniquePost.heap _ _ _ _ _ h (cell N k γ y ()), supp_prod]
  exact Finset.mem_union_right _ (Heap.dom_subset_supp _ (by simp))

theorem allocation_trial : Proven (trial (allocateOnly N k)) := by
  let L := (LTyR.arr .unit (freshExit (allocateOnly N k).Q) .one).wk (A := Addr)
  let v := numT (Γ := [Addr]) k
  have d : Proven (.reg .tot L (.op .alloc v (.app .stoup .unit))
      ((((specs N).sp .alloc).preAt v .unit).star .emp) (Fx.detNb.both .one)) := by
    refine .op (f := SEOp.alloc) (L := L) (𝓔 := HeapTypicality.effects N) (ε := Fx.one) v .unit
      (.conseq (.app (𝓔 := HeapTypicality.effects N) (ε := Fx.one) .stoup .unit (Fx.le_refl _)) ?_)
    rintro ⟨⟨γ, z⟩, a⟩ w ⟨p, _, hp, rfl, hj⟩
    rw [join_func hj (join_emp p)]
    change p = Heap.single a ((model N).val (numT (Γ := [Addr]) k) (γ, z)) at hp
    rw [val_numT] at hp
    subst p
    apply (freshExit_iff (Q := (allocateOnly N k).Q) γ () _).mpr
    exact ⟨a, by rw [Weakening.empty_support]; exact Finset.notMem_empty _, cell N k γ a ()⟩
  refine .conseq (.subEffectReg d ⟨False.elim, False.elim, fun _ => ⟨trivial, trivial⟩⟩) ?_
  exact fun _ w hw => ⟨w, emp, hw.1, rfl, join_emp w⟩

theorem allocation_blind (y : N) :
    ¬ Detects (allocateOnly N k).Q (Subst.ofRen (Ren.wk (A := Addr))) ((), y) := by
  let γ : (model N).env [] := ()
  have h : Hidden (allocateOnly N k).Q γ := by
    refine ⟨y, (), _, ?_, cell N k γ y (), isolated_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · rw [Weakening.empty_support]
      exact Finset.notMem_empty _
    · simp
    · change y ∉ supp (𝔸 := N) (PUnit.unit : PUnit.{1})
      rw [supp_punit]
      exact Finset.notMem_empty _
    · intro b hb
      simp [Heap.single_val, hb]
  rw [detects_iff _ _ (allocateOnly N k).uniquePost, Model.substEnv_ofRen, Model.renEnv_wk,
    supp_cons (I := model N) (A := Addr) γ y, supp_name, Weakening.empty_support]
  rintro (u | u)
  · exact Finset.notMem_empty y (u (Finset.mem_union_right _ (Finset.mem_singleton_self y)))
  · exact u h

end SSA.BasePreservation.IsolatedCell.Proofs
