module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolClosed2.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolClosed3.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolClosed3.lean
   Revision 990f4482dfe327f5a27021e26ae4f34469b577f9.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-closed-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸]

variable [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

/-- Relate a scheduler state to a valid pool with a fixed idle frame. Outputs must belong to the
main thread, but both result predicates are unrestricted. -/
structure RelRuns (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (t₀ : 𝔸)
    (g : Part 𝔸 W Fml) (D : Finset 𝔸) (σs : St 𝔸 S X) (w : W) (σ : Cfg 𝔸 S W Fml X) : Prop where
  /-- Match thread identifiers, trees, outputs and the lock table. -/
  corr : Corr t₀ D σs σ
  /-- The scheduler world is the first component of the entire product. -/
  whole : ∃ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ)
  /-- Every reachable state is sound and only the main thread may return. -/
  valid : Valid M sem (SSA.Pool.Env.still X g) (fun _ => Set.univ) (fun _ => Set.univ) t₀
    (D, σ, PUnit.unit)
  /-- All run-token names of any fitting product are known. -/
  runs : ∀ τ : Tok 𝔸 Fml, FitsAt sem σ g (w, τ) → τ.2.2.dom ⊆ D

end SC.Pool

end SSA
