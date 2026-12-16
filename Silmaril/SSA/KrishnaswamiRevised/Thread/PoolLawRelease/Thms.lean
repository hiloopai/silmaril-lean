module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawRelease

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawRelease.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **What `acquire ℓ; release ℓ; r` shows, `r` shows**, at each part with which both are safe.  The part
may have any share of the lock. -/
theorem LeSRev.acquire_release {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    LeSRev M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  LeSRev.proof_acquire_release hs hs'

/-- **`acquire-release₁`.**  `acquire ℓ; release ℓ; r ≃ r`, at each part with the whole cell of `ℓ`, not
held, with which both are safe.  The thread may stop with a part of `Sp`. -/
theorem EquivSRev.acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivSRev M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  EquivSRev.proof_acquire_release hW hE hsem hfull hs hs'

end Pool

end SSA
