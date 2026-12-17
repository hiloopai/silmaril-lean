module

public import Silmaril.SSA.KrishnaswamiLawRuns.Thread.PoolLawRuns.Thms
public import Silmaril.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkForkR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiForkRuns.Thread.PoolLawForkRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawForkRuns.lean
   Revision da05da6f8d7475cbe0d10f7d96104f91d302e04c. See docs/ssa/ssa-v2/comparisons/krishnaswami-fork-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool Machine
open scoped Pointwise ProdAlg

namespace LawRuns.SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
  {p : Part 𝔸 W Fml}

section ForkFork

variable {P₁ Q₁ P₂ Q₂ : Fml} {k₁ k₂ : Tree (thrSigF 𝔸 Fml S).R X}
  {r : 𝔸 → 𝔸 → Tree (thrSigF 𝔸 Fml S).R X}

/-- Swap two successive forks at an arbitrary stop post when both orders are valid on runs. -/
theorem LeR.fork_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    LeR M sem Sp D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  Proofs.LeR.fork_fork_runs hW hE hsem hv hv'

/-- Both fork orders have the same observations. The continuation receives each child’s id
in its original argument position. -/
theorem EquivR.fork_fork_runs (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p) :
    EquivR M sem Sp D (forkN P₁ Q₁ k₁ fun a => forkN P₂ Q₂ k₂ fun b => r a b)
      (forkN P₂ Q₂ k₂ fun b => forkN P₁ Q₁ k₁ fun a => r a b) p :=
  ⟨LeR.fork_fork_runs hW hE hsem hv hv',
    LeR.fork_fork_runs (r := fun b a => r a b) hW hE hsem hv' hv⟩

end ForkFork

end LawRuns.SC.Pool

end SSA

namespace SSA.SC.Pool.LeR
export _root_.SSA.LawRuns.SC.Pool.LeR (fork_fork_runs)
end SSA.SC.Pool.LeR

namespace SSA.SC.Pool.EquivR
export _root_.SSA.LawRuns.SC.Pool.EquivR (fork_fork_runs)
end SSA.SC.Pool.EquivR
