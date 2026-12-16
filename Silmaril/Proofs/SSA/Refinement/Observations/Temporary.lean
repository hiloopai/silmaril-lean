module

public import Silmaril.Proofs.SSA.Refinement.Observations.Blocked
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong3.Thms

/-! A fresh temporary lock as a concrete application of return rigidity.
Uses Neel Krishnaswami's four-clause newlock-destroy law and its run invariant. -/

public section

namespace SSA.Refinement.Observations.Proofs

open Pool SepAlg Nom Machine.DetCounter
open scoped ProdAlg
open Examples
attribute [local instance] Examples.parts Examples.tokens

variable {d f : Program} {E : Pool.Env ℕ World PUnit PUnit} {D : Finset ℕ}
  {σ : Config} {q : E.Q} {t : ℕ} {T : Tbl ℕ World PUnit} {o : Option PUnit}

private noncomputable abbrev finishLock (ℓ : ℕ) : Program :=
  destroyN ℓ (Tree.ret PUnit.unit)

private theorem move_lock (π : FinPerm ℕ) (ℓ : ℕ) :
    π • finishLock ℓ = finishLock (π ℓ) := by
  unfold finishLock destroyN
  erw [Tree.smul_node_mk (S := thrSigF ℕ PUnit sig), Tree.smul_ret]
  rfl

private theorem temporary_safe : SafeRetRev (mach ℕ) sem ∅ temporary owned := by
  have hsup : Supports (↑(∅ : Finset ℕ) : Set ℕ) temporary := by
    intro π _
    unfold temporary newlockN
    erw [Tree.smul_node_mk (S := thrSigF ℕ PUnit sig)]
    change newlockN PUnit.unit (fun ℓ => π • finishLock (π⁻¹ ℓ)) =
      newlockN PUnit.unit finishLock
    simp only [move_lock, FinPerm.apply_inv_self]
  have precise : Precise sem PUnit.unit := fun _ _ _ h k _ _ => h.trans k.symm
  refine Machine.safeD_newlockRev hsup precise rfl (join_comm (join_emp owned)) ?_
  intro ℓ _ p' hj
  have hl : Supports (↑(insert ℓ (∅ : Finset ℕ)) : Set ℕ) (finishLock ℓ) := by
    intro π hπ
    rw [move_lock, hπ ℓ (by simp)]
  exact Machine.safeD_destroyRev hl hj
    (fun _ _ _ _ => Machine.safeD_retRev (fun π _ => Tree.smul_ret π PUnit.unit) (Set.mem_univ _))

private theorem temporary_forward :
    Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ temporary (Tree.ret PUnit.unit) owned := by
  refine ⟨(EquivSRev.newlock_destroy tok_w1 mach_equivariant sem_equivariant temporary_safe ret_safe).1, ?_⟩
  rintro E _ B q t T o hd _ ho hf _ rfl q' ⟨B', τ, hr, live, _, stop⟩
  exfalso
  have good := GoodRev.reach hr (good_one_of_safeDRev temporary_safe hd ho hf)
  obtain ⟨z, fit⟩ := good.fits
  have start : NDRel E t PUnit.unit (Tree.ret PUnit.unit) owned 2
      (B, Cfg.one T t temporary owned o, q) (B, Cfg.one T t (Tree.ret PUnit.unit) owned o, q) :=
    .start (Finset.Subset.refl B)
  obtain ⟨⟨B'', ρ, q''⟩, _, run, rel⟩ := nd_isim.reach start hr
  cases rel with
  | @start _ _ T₁ _ _ _ _ _ =>
    obtain ⟨ℓ, fresh⟩ := Infinite.exists_notMem_finset (B' ∪ supp z.1 ∪ T₁.lk.dom)
    have none := FMap.not_mem_dom_iff.mp (fun h => fresh (Finset.mem_union_right _ h))
    have ent := FMap.val_single_self t (temporary, owned)
    obtain ⟨_, _, hs⟩ := can_newlockRev fit ent (good.safe _ _ _ ent) none
    exact stop _ (.inl (.mk fit hs (Finset.disjoint_singleton_left.mpr
      (fun h => fresh (Finset.mem_union_left _ h)))))
  | mid _ hl _ _ =>
    obtain ⟨_, hs⟩ := can_destroyRev fit (FMap.val_single_self _ _)
      (good.safe _ _ _ (FMap.val_single_self _ _)) hl
    exact stop _ (.inl (.mk fit hs (Finset.disjoint_empty_left _)))
  | done _ he =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rcases return_shape (fits_one_iff.mp hf) run with ⟨_, rfl, fit'⟩ | empty
    · obtain ⟨_, hs⟩ := return_enabled (M := mach ℕ) (D := B') fit'
      exact stop _ (.inl hs)
    · exact live empty

theorem temporary_equiv :
    Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ temporary (Tree.ret PUnit.unit) owned ∧
    Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ (Tree.ret PUnit.unit) temporary owned :=
  ⟨temporary_forward,
    temporary_forward.return_rigid tok_w1 mach_equivariant sem_equivariant dead_laws.2⟩

theorem temporary_fresh :
    ∃ B ℓ, ℓ ∉ ({0, 1} : Finset ℕ) ∧ ℓ ∈ B ∧ (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 temporary owned none, .unit)
      (B, Cfg.oneRet Tbl.nil 0 PUnit.unit owned none, .unit) := by
  obtain ⟨B, run⟩ := temporary_forward.finish dead_laws.2 (Finset.empty_subset _) test_start
    (stopOk_empty _) test_fit .refl
  rcases run.cases_head with e | ⟨_, hs, tail⟩
  · exact (Finset.singleton_ne_empty 0 (congrArg (fun v => v.2.1.pool.dom) e)).elim
  · cases hs with
    | @mk _ _ _ _ a _ _ z _ st dis =>
      have ha : a = 0 := Finset.mem_singleton.mp st.mem_pool
      subst a
      obtain ⟨ℓ, _, _, _, rfl, rfl, _⟩ := st.newlock_inv (FMap.val_single_self _ _)
      have fresh := Finset.disjoint_singleton_left.mp dis
      have grows := reach_names (Sys.SReach.reach tail)
      exact ⟨B, ℓ, fun h => fresh (Finset.mem_union_left _ h),
        grows (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self ℓ))), run⟩

end SSA.Refinement.Observations.Proofs
