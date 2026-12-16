module

public import Silmaril.SSA.LockAnnotations.Table.Defs

/-! The table component of Neel Krishnaswami's pool observations
(*ssa-v2*, concurrent/equations.md §4.16). -/

public section
namespace SSA.LockAnnotations.Table.Proofs

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A F W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {sem : F → Set (Part A W F)} {M : Machine A S W}
  {D : Finset A} {w : W} {t : A} {R R' : F} {k k' : A → X} {σ : Cfg A S W F X}

private theorem done {B D' : Finset A} {τ : Cfg A S W F X}
    (hr : RunG M sem emp D σ B D' τ) (he : σ.pool.dom = ∅) : τ = σ := by
  cases hr with
  | refl => rfl
  | step hs _ =>
    cases hs with
    | mk _ st _ =>
      have := st.mem_pool
      rw [he] at this
      exact (Finset.notMem_empty _ this).elim

private theorem returns {B D' : Finset A} {τ : Cfg A S W F X} {x : X} {p : Part A W F}
    (hr : RunG M sem emp D σ B D' τ) (one : σ.pool = FMap.single t (Tree.ret x, p)) :
    τ.lk = σ.lk := by
  cases hr with
  | refl => rfl
  | step hs rest =>
    cases hs with
    | @mk _ j _ _ _ _ st _ =>
      have jt : j = t := by simpa [one] using st.mem_pool
      subst j
      obtain ⟨_, _, rfl⟩ := st.ret_inv (one ▸ FMap.val_single_self _ _)
      rw [done rest (by change (σ.pool.erase t).dom = ∅; simp [one])]
      rfl

theorem recorded (he : Ends M sem (Env.still X emp) D
    (Cfg.closed t (create R k) (w, emp)) .unit σ .unit) :
    ∃ ℓ r, r ∈ sem R ∧ σ.lk = FMap.empty.insert ℓ (R, .free r) := by
  obtain ⟨hem, _, _, run⟩ := ends_still_iff.mp he
  cases run with
  | refl => exact (Finset.singleton_ne_empty _ hem).elim
  | step hs rest =>
    cases hs with
    | @mk _ j _ _ _ _ st _ =>
      have jt : j = t := Finset.mem_singleton.mp st.mem_pool
      subst j
      obtain ⟨ℓ, r, p, _, _, _, ha, rfl⟩ := st.newlock_inv (FMap.val_single_self _ _)
      obtain ⟨_, _, _, hm, _, _, rfl⟩ := ha.newlock_inv
      refine ⟨ℓ, r, hm, ?_⟩
      exact returns rest (fmap_single_insert ..)

theorem possible {r p : Part A W F}
    (hR : Precise sem R) (hm : r ∈ sem R) (hj : Join r p (w, emp)) :
    ∃ σ, Ends M sem (Env.still X emp) D
      (Cfg.closed t (create R k) (w, emp)) .unit σ .unit := by
  let c : Tree (thrSigF A F S).R X := create R k
  let z : Part A W F := (w, emp)
  let τ := Cfg.closed t c z
  have fit : FitsAt sem τ emp z := fitsAt_closed (join_emp z)
  obtain ⟨ℓ, fresh⟩ := Infinite.exists_notMem_finset (D ∪ supp w)
  obtain ⟨q, hq, _⟩ := join_xchg (join_comm hj)
    (join_cell_of_not_mem (ℓ := ℓ) (LCell.full false R) (Finset.notMem_empty ℓ))
  have ht : τ.pool.val t = some (c, z) := FMap.val_single_self _ _
  have a := Step.newlock (M := M) (g := emp) ht
    (TAct.newlock (sem := sem) (T := τ.toTbl) ℓ R r hR rfl hm hj hq)
  have a' := GStep.mk (D := D) fit a (Finset.disjoint_singleton_left.mpr fresh)
  obtain ⟨z', fit'⟩ := a.fits ⟨_, fit⟩
  let τ' := (τ.withTbl (τ.toTbl.lkIns ℓ (R, .free r))).setThr t (Tree.ret (k ℓ)) q
  have ht' : τ'.pool.val t = some (Tree.ret (k ℓ), q) := FMap.val_insert_self ..
  have b := Step.ret (M := M) (sem := sem) (g := emp) ht'
  have b' := GStep.mk (D := D ∪ {ℓ} ∪ supp w) fit' b (Finset.disjoint_empty_left _)
  refine ⟨_, ends_still_iff.mpr ⟨?_, _, _, .step a' (.step b' (.refl ..))⟩⟩
  change (((FMap.single t (c, z)).insert t (Tree.ret (k ℓ), q)).erase t).dom = ∅
  rw [fmap_single_insert]
  simp

variable [Nominal A X]

theorem formula_eq {r p : Part A W F}
    (hR : Precise sem R) (hm : r ∈ sem R) (hj : Join r p (w, emp))
    (hs : ShowsLe M sem D (create R k) (create R' k') (w, emp)) : R = R' := by
  obtain ⟨t, _⟩ := Infinite.exists_notMem_finset D
  let z : Part A W F := (w, emp)
  let D' := insert t (D ∪ supp z ∪ supp (emp : Part A W F))
  have hD : D ⊆ D' := fun _ ha => by simp [D', ha]
  have hz : supp z ⊆ D' := fun _ ha => by simp [D', ha]
  have hg : supp (emp : Part A W F) ⊆ D' := fun _ ha => by simp [D', ha]
  obtain ⟨τ, he⟩ := possible (M := M) (t := t) (k := k) (D := D') hR hm hj
  have he' := hs.ends (Env.still X emp) D' .unit t ⟨FMap.empty, FMap.empty⟩ none hD
    (start_still hg (Finset.mem_insert_self ..) hz) (by simp [StopOk])
    ⟨z, fitsAt_closed (join_emp z)⟩ τ .unit he
  obtain ⟨ℓ, r, _, h⟩ := recorded he
  obtain ⟨ℓ', r', _, h'⟩ := recorded he'
  have e := congrArg (fun a => a.val ℓ) (h.symm.trans h')
  rw [FMap.val_insert_self] at e
  by_cases eq : ℓ = ℓ'
  · subst ℓ'
    rw [FMap.val_insert_self] at e
    exact (Prod.mk.inj (Option.some.inj e)).1
  · rw [FMap.val_insert_of_ne _ eq _] at e
    cases e

end SSA.LockAnnotations.Table.Proofs
