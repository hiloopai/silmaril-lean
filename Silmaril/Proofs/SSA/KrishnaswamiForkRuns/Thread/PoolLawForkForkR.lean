module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkForkR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkForkR.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool.Proofs

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸}
  {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

theorem FFRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) (hG : Sound M sem E u)
    (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' := by
  cases h with
  | start hD hD₀ hK hsV =>
    obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd (FMap.val_single_self _ _)
    rcases hw.kind with e | e | ⟨k, e⟩ <;> cases e
  | @mid u D D' σ τ q a b' pp pp' pc ps hFr hD hM hpc hfit =>
    obtain ⟨-, -, π, hπ, -, e⟩ := hFr
    have eσ : σ = π • u.2.1 :=
      congrArg (fun x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q => x.2.1) e
    have h1 := hM.thr_s
    rw [eσ, Cfg.smul_pool, FMap.smul_val] at h1
    cases hv : u.2.1.pool.val (π⁻¹ t) with
    | none =>
      rw [hv] at h1
      cases h1
    | some x =>
      obtain ⟨c₀, p₀⟩ := x
      rw [hv] at h1
      have e₁ : π • c₀ = forkN P₂ Q₂ k₂ fun b => r a b :=
        congrArg Prod.fst (Option.some.inj h1)
      obtain ⟨a', κ', rfl, hk⟩ := node_of_smul_node e₁
      obtain ⟨z, -, hw⟩ := waits_of_dead_sound hG hd hv
      rcases hw.kind with e | e | ⟨k, e⟩ <;> rw [hk] at e <;> cases e
  | done hRen =>
    obtain ⟨-, -, π, hπ, hsub, e⟩ := hRen
    obtain ⟨D, σ, q⟩ := u
    obtain ⟨D', σ', q'⟩ := v
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (σ', q') = (π • σ, π • q) from e)
    refine ⟨_, Relation.ReflTransGen.refl, ?_,
      dead_names hW hE hsem hK' (dead_smul hE hsem hN hπ hd)⟩
    show (π • σ).pool.dom ≠ ∅
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)

variable {p : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem LeR.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeR M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  LeR.of_leS_pools hW (fun _ _ _ => subset_rfl) (LeS.fork_fork hW hE hsem hs hs')
    fun E _ D₁ q t T o hD hSt hF hK hK' hG hG' =>
      stuck_of_isim_ren hW hE hsem (ff_isim hW hE hsem hK.env)
        (fun _ _ _ h => by
          obtain ⟨π, hπ, e, -⟩ := h.same
          exact ⟨π, hπ, e⟩)
        (fun _ _ _ h hGu _ _ hKv hne hd => FFRel.dead hW hE hsem hK.env h hGu hKv hne hd)
        (FFRel.start (Finset.Subset.refl _) (Finset.Subset.refl _) hK hG') hK hK' hG hG'

end LawRuns.SC.Pool.Proofs

end SSA
