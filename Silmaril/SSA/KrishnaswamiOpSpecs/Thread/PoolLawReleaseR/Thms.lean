module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawReleaseR.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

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

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t ℓ : 𝔸}
  {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **A dead state of the left is after the `release`**, and is a dead state of the right, if the
part has the whole cell of the lock, not held. -/
theorem ARRel.dead (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : Fml} {p₀ : Part 𝔸 W Fml} (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : ARRel sem E t ℓ r p n u v)
    (hG : Sound M sem E u) (hK' : Known E v.1 v.2.1 v.2.2) (hne : u.2.1.pool.dom ≠ ∅)
    (hd : (sys M sem E).Dead u) :
    ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v' :=
  ARRel.proof_dead hW hE hsem hfull h hG hK' hne hd

/-- **`acquire-release₁`, on runs.**  `acquire ℓ; release ℓ; r ≃ r`, at each part with the whole cell of
`ℓ`, not held, with which both are safe.  The thread may stop with a part of `Sp`. -/
theorem EquivR.acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D r p) :
    EquivR M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  EquivR.proof_acquire_release hW hE hsem hSp hfull hs hs'

end Pool

end SSA
