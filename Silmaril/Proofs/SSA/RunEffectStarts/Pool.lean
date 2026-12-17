module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms

/-! Fitting starts in **Neel Krishnaswami**'s *ssa-v2*.
Silmaril proofs for `notes/concurrent/invariant-safety.md` §7.10
(L1, L6) at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

public section

namespace SSA.Pool.EffectStartsProofs

universe u
open Nom SepAlg
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

/-- A full unheld lock needs a precise invariant with a witness
compatible with the entire owned part. -/
theorem free_compatible {ℓ : A} {R : F} {p₀ : Part A W F}
    (hs : HasStart S X sem D p) (full : Join p₀ (cell W ℓ (LCell.full false R)) p) :
    Precise sem R ∧ ∃ r ∈ sem R, ∃ z, Join p r z := by
  obtain ⟨E, act, _, q, t, T, o, _, _, z, fit⟩ := hs
  let σ := Cfg.one T t (⊥ : Tree (thrSigF A F S).R X) p o
  have ht : σ.pool.val t = some (⊥, p) := FMap.val_single_self ..
  obtain ⟨_, _, owns⟩ := Cfg.take_thr fit.prod ht
  obtain ⟨r, hr⟩ := free_of_full fit.agree full owns
  have th : Slot.thr t ∈ σ.slots :=
    Cfg.thr_mem_slots.mpr ((σ.pool.hdom t).mpr (by rw [ht]; exact Option.some_ne_none _))
  have lk : Slot.lock ℓ ∈ σ.slots :=
    Cfg.lock_mem_slots.mpr ((σ.lk.hdom ℓ).mpr (by rw [hr]; exact Option.some_ne_none _))
  obtain ⟨_, _, _, lock, _, thread⟩ := BigJoin.take2 th lk (by simp) fit.prod
  obtain ⟨y, join, _⟩ := join_assoc' thread lock
  rw [Cfg.part_thr_of ht, Cfg.part_lock_of hr] at join
  exact ⟨fit.good.precise ℓ _ hr, r, fit.good.free ℓ _ _ hr, y, join⟩

variable [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}
  {e : X}

/-- A supported return separates the full comparison with bottom
from the nonblocking comparison exactly when the part admits a start. -/
theorem hasStart_iff_ret_not_le_bot (he : Supports (↑D : Set A) (Tree.ret e : Tree (thrSigF A F S).R X)) :
    HasStart S X sem D p ↔ ¬ LeRet M sem D (Tree.ret e) ⊥ p := by
  constructor
  · intro hs le
    exact LeRet.not_bot hs (.refl le.valid) le
  · intro hn
    by_contra hs
    exact hn (LeR.of_not_hasStart hs he (fun π _ => Tree.smul_bot π))

end SSA.Pool.EffectStartsProofs
