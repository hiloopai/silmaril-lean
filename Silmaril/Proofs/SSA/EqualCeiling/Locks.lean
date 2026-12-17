module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.UniformTotal.Levels.Defs

/-! **Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §4 (O1)(c),
revision `95e9c8ce9ffb4a0ef2b90529e09df2e79f50fad2`.
Independent Silmaril extension to a common ceiling. See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.EqualCeiling.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ}

variable {ℓ k t : A} {R H : F} {g z : Part A W F}

-- Move all of the observer's part to the thread, preserving the total product.
omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] [Nominal A X] in
private theorem collect {T : Tbl A W F} {v : Part A W F} (j : Join p g v) :
    FitsAt sem (Cfg.one T t c v none) emp z ↔ FitsAt sem (Cfg.one T t c p none) g z := by
  rw [← Cfg.one_setThr T t c p v none]
  exact fitsAt_thr_iff (FMap.val_single_self ..) j (join_comm (join_emp _))

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] [Nominal A X] in
/-- A thread can own the whole free lock and a different whole held lock.
The environment owns nothing and the free lock protects the empty part. -/
theorem fits_whole (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem R)
    (c : Tree (thrSigF A F S).R X) :
    FitsAt sem (Cfg.one (tbl2 ℓ R k H) t c (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) none)
      emp (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) := by
  exact (collect (join_comm (join_cell2 (cjoin_half_free R) (cjoin_half H)))).mpr
    (fitsAt_two ne pr ph mem c)

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] [Nominal A X] in
/-- At the free half of ℓ the observer holds the other half and owns
a whole free cell at k. The observer holds just one lock. -/
theorem fits_share (ne : ℓ ≠ k) (pr : Precise sem R) (ph : Precise sem H) (mem : emp ∈ sem H)
    (c : Tree (thrSigF A F S).R X) :
    FitsAt sem (Cfg.one (tbl2 k H ℓ R) t c (cell W ℓ (halfCell false R)) none)
      (cell2 W k (LCell.full false H) ℓ (halfCell true R))
      (cell2 W k (LCell.full false H) ℓ (LCell.full true R)) := by
  obtain ⟨_, j, all⟩ := join_assoc (join_comm (join_cell (W := W) (cjoin_half R)))
    (join_cell_cell2 ne.symm (LCell.full false H) (LCell.full true R))
  obtain rfl := join_func j (join_cell_cell2 ne.symm _ _)
  exact (collect all).mp (fits_whole ne.symm ph pr mem c)

omit [∀ i, Nominal A (S.Arg i)] [∀ i, Nominal A (S.Ret i)] in
/-- A reservation for the stationary observer and a two-lock table. -/
theorem still_start (ℓ k : A) (R H : F) (t : A) (p g : Part A W F) (D : Finset A) :
    ∃ K, D ⊆ K ∧ Start (Env.still X g) K (tbl2 ℓ R k H) t p none PUnit.unit := by
  let K := {ℓ, k, t} ∪ D ∪ supp p ∪ supp g ∪ supp R ∪ supp H
  have cover : {ℓ, k, t} ⊆ K ∧ D ⊆ K ∧ supp p ⊆ K ∧ supp g ⊆ K ∧ supp R ⊆ K ∧ supp H ⊆ K := by
    have h : {ℓ, k, t} ∪ D ∪ supp p ∪ supp g ∪ supp R ∪ supp H ⊆ K := subset_rfl
    simpa only [Finset.union_subset_iff, and_assoc] using h
  obtain ⟨keys, sub, hp, hg, hr, hh⟩ := cover
  have hk : k ∈ K := keys (by simp)
  have hl : ℓ ∈ K := keys (by simp)
  refine ⟨K, sub, Env.still_named hg, keys (by simp), ?_, hp, fun _ h => (nomatch h), fun _ _ => rfl⟩
  exact Tbl.supports_iff.mpr ⟨FMap.supports_insert
    (FMap.supports_single hk (supports_pair (supports_iff_supp.mpr hh) (fun _ _ => rfl)))
    hl (supports_pair (supports_iff_supp.mpr hr) (fun π _ => congrArg LockE.free (NomSepAlg.smul_emp π))),
    FMap.supports_empty⟩

/-- The complement taking the half to the larger holding. -/
theorem split_whole (ne : ℓ ≠ k) (R H : F) :
    Join (cell W ℓ (halfCell false R)) (cell2 W k (LCell.full true H) ℓ (halfCell false R))
      (cell2 W ℓ (LCell.full false R) k (LCell.full true H)) := by
  obtain ⟨_, j, all⟩ := join_assoc (join_cell (W := W) (cjoin_half_free R))
    (join_comm (join_cell_cell2 ne (LCell.full false R) (LCell.full true H)))
  obtain rfl := join_func j (join_cell_cell2 ne.symm _ _)
  exact all

/-- Everything compatible with the stationary observer is compatible
with the complement. A whole cell excludes every other share at k. -/
theorem swap_held (ne : ℓ ≠ k) (j : Join p (cell2 W k (LCell.full false H) ℓ (halfCell true R)) z) :
    ∃ u, Join p (cell2 W k (LCell.full true H) ℓ (halfCell false R)) u := by
  obtain ⟨_, jl, jk⟩ := join_assoc' j (join_cell_cell2 ne.symm _ _)
  have jk' := cell_flip_part jk (cell_full_sub (Sub.of_join_right jk)) rfl true
  obtain ⟨_, jk'', jl'⟩ := join_xchg jl jk'
  obtain ⟨_, atKey, _⟩ := cell_sub (Sub.of_join_right jl')
  have held := (cell_sub_fml (Sub.of_join_right jl') atKey).2 rfl
  have jl'' := cell_flip_part jl' atKey held.symm false
  obtain ⟨_, both, all⟩ := join_assoc jk'' jl''
  obtain rfl := join_func (join_comm both) (join_cell_cell2 ne.symm _ _)
  exact ⟨_, all⟩

omit [Infinite A] [Nominal A F] in
/-- The second key is the unique held lock. The recorded singleton
lockset is exact, including for a holder of only a fraction. -/
theorem one_held (ne : ℓ ≠ k) {cl d : LCell F} (free : cl.held = false) (yes : d.held = true) :
    HeldInv lvl (cell2 W ℓ cl k d) {lvl d.fml} ∧
      TotalBounds.heldLevels lvl (cell2 W ℓ cl k d) = {lvl d.fml} := by
  let v := cell2 W ℓ cl k d
  have atK : v.2.2.1.val k = some d := by
    change ((FMap.single k d).insert ℓ cl).val k = _
    rw [FMap.val_insert_of_ne _ ne.symm, FMap.val_single_self]
  have onlyK {a : A} {x : LCell F} (atX : v.2.2.1.val a = some x) (held : x.held = true) :
      a = k ∧ x = d := by
    by_cases h : a = k
    · subst a
      exact ⟨rfl, Option.some.inj (atX.symm.trans atK)⟩
    change ((FMap.single k d).insert ℓ cl).val a = _ at atX
    by_cases h' : a = ℓ
    · subst a
      rw [FMap.val_insert_self] at atX
      obtain rfl := Option.some.inj atX
      cases free.symm.trans held
    · rw [FMap.val_insert_of_ne _ h', FMap.val_single_of_ne h] at atX
      cases atX
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro _ _ atX held
    rw [(onlyK atX held).2]
    exact Finset.mem_singleton_self _
  · intro _ _ _ _ atX atY heldX heldY _
    exact (onlyK atX heldX).1.trans (onlyK atY heldY).1.symm
  · ext n
    constructor
    · rintro ⟨_, _, atX, held, rfl⟩
      rw [(onlyK atX held).2]
      rfl
    · rintro rfl
      exact ⟨k, d, atK, yes, rfl⟩

end SSA.Pool.EqualCeiling.Proofs
