module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms

/-! Fitting starts in **Neel Krishnaswami**'s *ssa-v2*.
Silmaril proofs for `notes/concurrent/invariant-safety.md` §7.10
(L1–L4, L6) at `9ec707a6a204412aa593cb94d6ebdd81dbcd44e3`. -/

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

/-- Sequence read-only trees using a reservation-indexed return post.
Test the continuation only at the unchanged part and values supported
by the original reservation. Its bound may use any finite set of names. -/
theorem bind_of_post {Y : Type u} [Nominal A Y]
    (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
    (hs : ∀ (π : FinPerm A) φ r, r ∈ sem φ → π • r ∈ sem (π • φ))
    {c : Tree (thrSigF A F S).R X} {d : X → Tree (thrSigF A F S).R Y}
    {Mid : Finset A → Set (X × Part A W F)}
    (hd : FunSupports (↑D : Set A) d) (hp : supp p ⊆ D)
    (hc : ValidRuns M sem Mid (fun _ => ∅) D c p) (ro : RoR M sem D c p)
    (next : ∀ K x, D ⊆ K → supp x ⊆ D → (x, p) ∈ Mid K → ∃ J, RoR M sem J (d x) p)
    (hv : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (c.bind d) p) :
    RoR M sem D (c.bind d) p := by
  refine RoR.bind hw hm he hi hs hd subset_rfl ro ?_ hv
  intro start x le
  obtain ⟨K, sub, mem⟩ := LeRet.mem_post start le hc
  obtain ⟨J, upper⟩ := next K x sub (LeRet.supp_ret le) mem
  have sup : Supports (↑D : Set A) (d x) :=
    fun π fix => (hd π fix x).trans (congrArg d (Tree.supports_ret_iff.mp le.valid'.sup π fix))
  have bound := upper.mono (Finset.subset_union_right (s₁ := D))
  have valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) (D ∪ J) (d x) p := by
    rcases bound with ⟨_, h⟩ | h <;> exact h.valid
  have small := ValidRuns.forget (Sp := fun _ => ∅) hw he hs sup (fun _ _ _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ h => h.elim) valid
  exact RoR.forget hw he hs small hp bound

end SSA.Pool.EffectStartsProofs
