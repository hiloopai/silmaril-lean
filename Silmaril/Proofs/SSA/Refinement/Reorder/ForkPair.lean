module

public import Silmaril.SSA.Refinement.Reorder.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
import Silmaril.Proofs.SSA.Refinement.Reorder.Flip
import Silmaril.Proofs.SSA.Refinement.Reorder.Before
import Silmaril.Proofs.SSA.Refinement.Reorder.Step

/-! Adapted from Neel Krishnaswami’s SC `PoolLawForkFork`. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Reorder.Proofs

universe u

open Nom SepAlg Pool NoFault
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

variable {E : Pool.Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸} {P₁ Q₁ P₂ Q₂ : Fml}
  {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X} {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

variable {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

-- A joint deadlock is possible only after both forks. The middle phase
-- compares the upper pool to a renamed lower pool with a reserved fresh id.
private theorem at_end (h : Flip M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v)
    (nf : Free M sem E u) (fit : Fits sem u.2.1 (E.part u.2.2)) (hd : (sys M sem E).Dead u) :
    RenRel E D₀ u v := by
  cases h with
  | start _ _ _ _ => exact (no_dead_fork nf fit (.refl _) (FMap.val_single_self _ _) hd).elim
  | resume rel =>
    cases rel with
    | start _ _ _ _ => exact (no_dead_fork nf fit (.refl _) (FMap.val_single_self _ _) hd).elim
    | @mid u D D' σ τ q a b' pp pp' pc ps fresh _ pair _ _ =>
      obtain ⟨_, _, π, _, _, eq⟩ := fresh
      have same : σ = π • u.2.1 := congrArg (fun x => x.2.1) eq
      have node := Cfg.pool_smul_node π⁻¹ pair.thr_s
      rw [same, inv_smul_smul] at node
      exact (no_dead_fork nf fit (.refl _) node hd).elim
    | done h => exact h

variable {p : Part 𝔸 W Fml}

theorem flip_order (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {tests : Set (Observations.Test 𝔸 S W Fml X)} (disabled : ∀ H ∈ tests, ∀ σ b, H σ b → b)
    {D : Finset 𝔸}
    (hs : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : NoFault.Domain M sem (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    NoFault.Order M sem tests (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p := by
  refine ⟨hs, hs', fun E _ K q t T o sub start tok fit => ?_⟩
  have l := Ready.start hW hsem hs sub start fit
  have v := Ready.start hW hsem hs' sub start (fits_one_iff.mp fit)
  have rel := Flip.start (Finset.Subset.refl K) (Finset.Subset.refl K) l.known v
  let sim := flip_sim (P₁ := P₁) (Q₁ := Q₁) (P₂ := P₂) (Q₂ := Q₂) (t := t)
    (k₁ := k₁) (k₂ := k₂) (r := r) hW hE hsem start.env
  refine ⟨PoolLe.of_isim_ren hE hsem sim v.known (fun _ _ _ a => a.same) rel, ?_⟩
  rintro H mem q' ⟨B, σ, path, live, nb, test⟩
  have hd : (sys M sem E).Dead (B, σ, q') := ⟨nb, disabled H mem _ _ test⟩
  obtain ⟨⟨L, τ, x⟩, _, run, related⟩ := sim.reach rel path
  obtain ⟨_, _, π, fix, _, eq⟩ := at_end related (l.free.reach path) (fits_reach path fit) hd
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨N, restored⟩ := reach_rename hE hsem v.known fix run
  have dead' := dead_names hW hE hsem (Known.reach hW restored v.known) hd
  refine ⟨N, σ, restored, live, nb, ?_⟩
  exact Eq.mp (congrArg (H σ) (propext (iff_of_true hd.2 dead'.2))) test

end SSA.Refinement.Reorder.Proofs
