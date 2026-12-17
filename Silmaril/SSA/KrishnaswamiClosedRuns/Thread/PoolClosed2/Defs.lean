module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed2.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed2.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped Pointwise

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}
  {B : Finset 𝔸}

/-- Reach a state satisfying P in exactly the indicated number of scheduler pool steps. -/
inductive PoolReachN (M : Machine 𝔸 S W) (P : St 𝔸 S X → W → Prop) : ℕ → St 𝔸 S X → W → Prop
  /-- The initial state satisfies the predicate. -/
  | here {σ : St 𝔸 S X} {w : W} : P σ w → PoolReachN M P 0 σ w
  /-- Prepend a scheduler step to the remaining run. -/
  | step {n : ℕ} {σ σ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸} :
      PoolStep M σ w B σ' w' → PoolReachN M P n σ' w' → PoolReachN M P (n + 1) σ w

end Machine

end SSA
