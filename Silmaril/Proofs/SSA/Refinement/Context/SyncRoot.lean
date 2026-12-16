module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Heads

/-! Synchronization for Neel Krishnaswami’s SC pools. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) E.Q] {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ τ : Cfg 𝔸 S W Fml Y} {ρ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {q : E.Q} {t : 𝔸}
  {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem sync_heads (r : SyncM M sem d d' t Q D ρ σ τ (E.part q))
    (nr : ∀ z p, ρ.pool.val t ≠ some (Tree.ret (Sum.inr z), p)) (nb : ¬ σ.AtBot) :
    PRel (Head (fun _ _ => True) Eq) Eq τ σ := by
  refine common_shadow r.right r.left ?_
  rintro i a p _ _ ent rfl rfl
  have notBot : a ≠ ⊥ := by
    intro e
    obtain ⟨_, h, rfl⟩ := r.left.thr ent
    rw [e, Tree.bot_bind] at h
    exact nb ⟨i, p, h⟩
  exact bind_heads _ _ notBot (r.ne_inr nr ent)

theorem sync_none (hw : NomSepAlg.W1 𝔸 W)
    (r : SyncM M sem d d' t (fun _ => ∅) D ρ σ τ (E.part q)) (kn : Known E D σ q) (id : t ∈ D) :
    Observations.PoolOrder M sem {Observations.dead} E D σ τ q := by
  refine NoFault.poolOrder_of_until
    (sync_untilM (Qt := fun _ => ∅) (Sp := fun _ => ∅) (J := fun _ => True)
      hw (fun _ _ _ => subset_rfl) (fun _ _ _ _ => trivial)) ?_ ?_ ?_
    (SyncStM.mk r kn id (fun _ => stopOk_empty _)
      (iff_of_false (fun h => h) fun ⟨_, _, e⟩ => (r.no_inr e).2) trivial)
  · rintro _ _ ⟨h, _⟩
    exact ⟨rfl, h.eq_of_empty⟩
  · rintro _ _ ⟨h, _, _, _, nr, _⟩ _ rfl live nb disabled
    have roots := sync_heads h (fun z p e => nr.mpr ⟨z, p, e⟩) nb
    exact ⟨_, _, .refl _, roots.pool.dom_eq ▸ live, same_dead roots ⟨nb, disabled⟩⟩
  · rintro _ _ ⟨h, _, _, _, ret, _⟩
    obtain ⟨_, _, ent⟩ := ret.mp trivial
    exact (h.no_inr ent).2.elim

end SSA.Refinement.Context.Proofs
