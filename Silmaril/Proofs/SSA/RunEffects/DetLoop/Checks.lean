module

public import Silmaril.SSA.RunEffects.DetLoop.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Specs.Thms

/-! A client of the independent proof of Neel Krishnaswami's DetLoop.
Allocation makes fresh addresses and can feed them back as loop states. -/

public section

namespace SSA.RunEffects.DetLoop.Proofs

open Nom SepAlg Pool Designated.Ref Designated.SC.Std
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem alloc_det (v : Val A) (w : Heap A) :
    (model A).Mt.Det (Tree.op (allocA v)) {w} := by
  intro _ _ _ u _
  obtain ⟨l, fresh⟩ := Infinite.exists_notMem_finset (supp (𝔸 := A) u ∪ supp v)
  have act := SSA.Std.step_allocD16 v u
  let O := {o | ∃ l, l ∉ supp (𝔸 := A) u ∧ l ∉ supp (𝔸 := A) v ∧
    o = Res.mk {l} (l, u.set l v)}
  have mem : Res.mk {l} (l, u.set l v) ∈ O :=
    ⟨l, fun h => fresh (Finset.mem_union_left _ h), fun h => fresh (Finset.mem_union_right _ h), rfl⟩
  have eq : O = {Res.mk {l} (l, u.set l v)} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨mem, fun z hz => deterministic_alloc _ _ _ act z hz _ mem⟩
  exact Machine.oneOut_op ((mt_step .alloc v u).trans (act.trans (congrArg some eq)))

private theorem tail_smul (back : Bool) (π : FinPerm A) (x : A) :
    π • (Tree.ret (if back then Sum.inr x else Sum.inl x) : (model A).T (A ⊕ A)) =
      Tree.ret (if back then Sum.inr (π • x) else Sum.inl (π • x)) := by
  cases back <;> exact Tree.smul_ret π _

private theorem body_smul (back : Bool) (π : FinPerm A) (x : A) :
    π • allocBody back x = allocBody back (π • x) := by
  unfold allocBody
  rw [Tree.smul_bind, Tree.smul_op]
  congr 1
  funext y
  change A at y
  exact (tail_smul back π (π⁻¹ • y)).trans (by rw [smul_inv_smul])

private theorem body_det (back : Bool) (x : A) (w : Heap A) :
    (model A).Mt.Det (allocBody back x) {w} := by
  have hm := Model.mt_persAct (I := model A) SSA.Std.localActD16 Heap.w1
  let a := allocA (.name x)
  have sup := Tree.supports_op (supp_supports (𝔸 := A) a)
  exact Machine.psiDet_bind mt_equivariant mt_noInvent Heap.w1 hm sup
    (fun π _ y => tail_smul back π y) (alloc_det (.name x) w)
    (fun K _ u _ => Machine.psiDet_ret (D := K) _ u)

theorem allocLoop (back : Bool) (x : A) (p : Part A (Heap A) (thr A).Fml) :
    Pool.DetR (model A).Mt (thr A).sem {x}
      (Tree.dagger (fun i => (allocBody back i).thrF) x) p := by
  let c : A → (thr A).Tr (A ⊕ A) := fun i => (allocBody back i).thrF
  have equiv : FunSupports (↑(∅ : Finset A) : Set A) c := by
    intro π _ i
    exact (Tree.smul_thrF π _).trans (congrArg Tree.thrF (body_smul back π i))
  have body (D : Finset A) (i : A) (r : Part A (Heap A) (thr A).Fml)
      (hi : Supports (↑D : Set A) (Tree.ret i : (thr A).Tr A)) :
      ValidRuns (model A).Mt (thr A).sem (fun _ => Set.univ) (fun _ => ∅) D (c i) r ∧
        Pool.DetR (model A).Mt (thr A).sem D (c i) r := by
    have sup : Supports (↑D : Set A) (allocBody back i) := fun π fix => by
      rw [body_smul, Tree.supports_ret_iff.mp hi π fix]
    have det := body_det back i r.1
    have valid := DetSeq.valid_base Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
      (thr A).sem_smul (p := r) sup det
    exact ⟨valid, ∅, allocBody back i, sup.mono Finset.subset_union_left, det,
      (LeR.refl valid).mono Finset.subset_union_left⟩
  have start : Supports (↑({x} : Finset A) : Set A) (Tree.ret x : (thr A).Tr A) :=
    Tree.supports_ret_iff.mpr (fun π fix => fix x (Finset.mem_singleton_self x))
  refine DetLoop.standard (J := fun _ => Set.univ) (fun _ _ _ => subset_rfl) equiv ?_ ?_
    (Finset.empty_subset _) start (Set.mem_univ _)
  · intro D i r _ hi _
    exact (body D i r hi).1.conseq (fun _ ⟨y, _⟩ _ => by cases y <;> exact True.intro)
      (fun _ => subset_rfl)
  · exact fun D i r _ hi _ => (body D i r hi).2

end SSA.RunEffects.DetLoop.Proofs
