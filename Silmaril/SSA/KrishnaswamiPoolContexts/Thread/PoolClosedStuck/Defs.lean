module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolStuck.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosedStuck.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {σ σ' : St 𝔸 S X} {w w' : W}

/-- A state of the pool that is stuck is stuck under a permutation. -/
theorem PoolStuck.smul (hE : M.Equivariant) (h : PoolStuck M σ w) (π : FinPerm 𝔸) :
    PoolStuck M (π • σ) (π • w) := by
  have hb := (body_blocked_iff.2 h).smul (withSched_equivariant hE) π
  rw [smul_body] at hb
  exact body_blocked_iff.1 hb

/-- A run of the pool to a state that is stuck, with the number of its steps. -/
inductive PoolDeadN (M : Machine 𝔸 S W) : ℕ → St 𝔸 S X → W → Prop
  | here {σ : St 𝔸 S X} {w : W} : PoolStuck M σ w → PoolDeadN M 0 σ w
  | step {n : ℕ} {σ σ' : St 𝔸 S X} {w w' : W} {B : Finset 𝔸} :
      PoolStep M σ w B σ' w' → PoolDeadN M n σ' w' → PoolDeadN M (n + 1) σ w

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-! ## The main thread has no run token -/

/-- The main thread has no run token, and it is in the pool or it has returned. -/
def MainOk (t₀ : 𝔸) (σ : Cfg 𝔸 S W Fml X) : Prop :=
  t₀ ∉ σ.tok.dom ∧ (t₀ ∈ σ.pool.dom ∨ t₀ ∈ σ.out.dom)

end Pool

end SSA
