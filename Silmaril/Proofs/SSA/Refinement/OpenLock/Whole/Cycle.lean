module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress

/-! At a named start the whole-cell round trip takes exactly two steps and keeps the known names. -/

public section

namespace SSA.Refinement.OpenLock.Whole.Proofs

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}

private theorem step_fits {v w} (h : (sys M sem E).step v w) : Fits sem w.2.1 (E.part w.2.2) := by
  cases h with
  | mk fit step _ => exact step.fits ⟨_, fit⟩

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}

variable [MulAction (FinPerm A) E.Q]

/-- A full unheld share lets this thread take the lock at once. In a known
pool the acquisition cannot expand the set of known names. -/
theorem take (hk : Known E D σ q) (fit : Fits sem σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ v p', σ.lk.val ℓ = some (R, .free v) ∧ Held sem ℓ R v p' p ∧
      (sys M sem E).step (D, σ, q) (D, (σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t r p', q) := by
  obtain ⟨v, tab⟩ := free fit val full
  obtain ⟨z, hz⟩ := fit
  obtain ⟨_, _, p', _, _, act⟩ := hz.acquire val rfl full tab
  obtain ⟨_, held, same, _⟩ := Held.of_acquire act hz.good
  have eq := (Prod.mk.inj (Option.some.inj (same.symm.trans tab))).1
  rw [eq] at held
  have hv := LockE.supp_of_free (Tbl.supports_lk (Cfg.supports_tbl hk.pool) tab).2.2
  have st := Step.acquire (M := M) (g := E.part q) val act
  have joint := EStep.mk (D := D) hz st (Finset.disjoint_empty_left _)
  rw [Finset.union_eq_left.mpr hv, Finset.union_eq_left.mpr (hk.supp_whole hz)] at joint
  exact ⟨v, p', tab, held, joint⟩

theorem cycle (hW : NomSepAlg.W1 A W) {T : Tbl A W F} {o : Option F}
    (hk : Known E D (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) q)
    (fit : Fits sem (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) (E.part q))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ u, (sys M sem E).step (D, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q) u ∧
      (sys M sem E).step u (D, Cfg.one T t r p o, q) := by
  obtain ⟨v, p', tab, held, st⟩ := take (M := M) hk fit (FMap.val_single_self ..) full
  let U := T.lkIns ℓ (R, .held)
  let next := Cfg.one U t (releaseN ℓ r) p' o
  have move : (sys M sem E).step (D, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q)
      (D, next, q) := by simpa only [next, U, Cfg.one, one_setThr] using st
  refine ⟨_, move, ?_⟩
  have hkn := Known.step hW hk move
  obtain ⟨_, hz⟩ := step_fits move
  have act := held.release (T := U) (FMap.val_insert_self ..)
  have release := Step.release (M := M) (g := E.part q) (σ := next) (FMap.val_single_self ..) act
  have joint := EStep.mk (D := D) hz release (Finset.disjoint_empty_left _)
  change T.lk.val ℓ = some (R, .free v) at tab
  rw [Finset.union_empty, Finset.union_eq_left.mpr (hkn.supp_whole hz)] at joint
  simpa only [next, U, Cfg.one, one_setThr, Tbl.lkIns_lkIns, Tbl.lkIns_self tab, sys] using joint

end SSA.Refinement.OpenLock.Whole.Proofs
