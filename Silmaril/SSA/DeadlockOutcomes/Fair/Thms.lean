module

public import Silmaril.SSA.DeadlockOutcomes.Fair.Defs
public import Silmaril.SSA.DeadlockOutcomes.Locks.Thms
import Silmaril.Proofs.SSA.DeadlockOutcomes.Fair.Handler

/-!
# Deadlock and fair scheduling of Neel Krishnaswami’s pools
-/

public section

universe u

namespace SSA.DeadlockOutcomes

open Nom FairPools

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {m : FairPools.Mode} {σ : St 𝔸 S X} {w : W}

/-- Weak and strong deadline scheduling preserve *all* finite blocked observations. -/
theorem fairBlocked_iff : FairBlocked M m σ w ↔ M.PoolDeadlocks σ w :=
  Proofs.fairBlocked_iff

theorem legacy_fair : legacy (fair M m σ w) = runFair M m σ w :=
  Proofs.legacy_fair

/-- Fairness only filters divergence. A thread at bottom requires no infinite history. -/
theorem fair_eq (hE : M.Equivariant) :
    fair M m σ w = {a ∈ pool M σ w |
      a = .diverge → ReachesBottom M (σ, w) ∨ FairPath M m (σ, w)} :=
  Proofs.fair_eq hE

/-- If the raw pool cannot diverge, fairness changes none of the four observations. -/
theorem fair_of_no_divergence (hE : M.Equivariant) (hn : ¬ M.PoolDiverges σ w) :
    fair M m σ w = pool M σ w :=
  Proofs.fair_of_no_divergence hE hn

/-- The deadlock introduced by exchanging the acquisitions survives both policies. -/
theorem fair_locks (hE : M.Equivariant) (swap : Bool) :
    fair M m (St.init (Locks.program swap)) w = Locks.results swap w :=
  Proofs.fair_locks hE swap

end SSA.DeadlockOutcomes
