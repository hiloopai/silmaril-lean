module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAcquire.lean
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

/-- The safety of `acquire m; acquire ℓ; r` gives it. -/
theorem AcqThen.of_safeDRev {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {m ℓ : 𝔸}
    {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D (acquireN m (acquireN ℓ r)) p) : AcqThen sem m ℓ p :=
  AcqThen.proof_of_safeDRev hs

variable {E : Env 𝔸 W Fml X} {t ℓ m : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **What `acquire ℓ; acquire m; r` shows, `acquire m; acquire ℓ; r` shows**, at each part with which both
are safe. -/
theorem LeSRev.acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    LeSRev M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  LeSRev.proof_acquire_acquire hs hs'

/-- **`acquire-acquire`.**  `acquire ℓ; acquire m; r ≃ acquire m; acquire ℓ; r`, at each part with which
both are safe.  The thread may stop with a part of `Sp`. -/
theorem EquivSRev.acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    EquivSRev M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  ⟨LeSRev.acquire_acquire hs hs', LeSRev.acquire_acquire hs' hs⟩

end Pool

end SSA
