module

public import Silmaril.SSA.KrishnaswamiStageOps.Thread.PoolLawForkForkR.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkForkR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkForkR.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D₀ : Finset 𝔸} {t : 𝔸}
  {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- Transfer joint deadlock. A sound pool whose parent is poised to fork cannot be dead. -/
theorem FFRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named D₀) {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : FFRel M sem E D₀ t P₁ Q₁ P₂ Q₂ k₁ k₂ r n u v) (hG : Sound M sem E u)
    (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅) (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' :=
  Proofs.FFRel.dead hW hE hsem hN h hG hK' hne hd

variable {p : Part 𝔸 W Fml}

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- Swap forks in the five-observation order given threadwise safety and an empty stop post. -/
theorem LeR.fork_fork (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeR M sem (fun _ => ∅) D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  Proofs.LeR.fork_fork hW hE hsem hs hs'

end LawRuns.SC.Pool

end SSA

namespace SSA.SC.Pool.LeR
export _root_.SSA.LawRuns.SC.Pool.LeR (fork_fork)
end SSA.SC.Pool.LeR
