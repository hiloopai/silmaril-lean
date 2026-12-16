module

public import Silmaril.SSA.ExecGhost.Runs.Defs
import Silmaril.Proofs.SSA.ExecGhost.Runs

/-!
# Bidirectional S12 for Krishnaswami's pool and scheduler

New Silmaril proofs. For fresh names we use the chain construction of
*ssa-v2*, lean/SSA/Thread/PoolClosed2.lean. See NOTICES/KrishnaswamiSSA.
-/

public section

namespace SSA.ExecGhost

open Nom Machine Relation

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] [NomSepAlg 𝔸 W]
  {p : S.Kind → Kind} {M : Machine 𝔸 S W} {σ τ σ' τ' : St 𝔸 S X} {w w' : W}

/-- Every reachable source state projects, up to fresh names, to a
reachable state with the same physical state and lock table. -/
theorem erase_reaches (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches σ w σ' w') :
    ∃ (π : FinPerm 𝔸) (τ' : St 𝔸 S X), M.PoolReaches τ w τ' (π • w') ∧
      Link (Erases p) (π • σ') τ' :=
  Proofs.erase_reaches hE L hv hr

theorem lift_reaches (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches τ w τ' w') :
    ∃ (π : FinPerm 𝔸) (σ' : St 𝔸 S X), M.PoolReaches σ w σ' (π • w') ∧
      Link (Erases p) σ' (π • τ') ∧ Valid p M σ' (π • w') :=
  Proofs.lift_reaches hE L hv hr

/-- No specification or ghost node is ever executed on the erased side. -/
theorem erased_runnable (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hr : M.PoolReaches τ w τ' w') {i : Thr 𝔸} {a : (thrSig 𝔸 S).Act}
    {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X} (ht : τ'.tree i = some (Tree.node a f)) :
    classify p a.kind = .run :=
  Proofs.erased_runnable hE L hv hr ht

/-- S12 for arbitrary finite scheduler pools. No safety or termination
premise is imposed on visible actions or on the lock protocol. -/
theorem same_runs (hE : M.Equivariant) (L : Link (Erases p) σ τ) (hv : Valid p M σ w) :
    SameRuns M σ τ w :=
  Proofs.same_runs hE L hv

end SSA.ExecGhost
