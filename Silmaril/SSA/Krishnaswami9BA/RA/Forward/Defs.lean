module

public import Silmaril.SSA.KrishnaswamiB387.RA.Forward.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Can.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Forward.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped ProdAlg

namespace RAV

open Pool

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- Each pool that is good at `D` and `σ`, for any postconditions at `ret` that are monotone in
the names known, is good at `D'` and `σ'`. -/
def GoodKept (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml)
    (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) : Prop :=
  ∀ Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml), (∀ t D₁ D₂, D₁ ⊆ D₂ → Qr t D₁ ⊆ Qr t D₂) →
    GoodQRev M sem Qr D σ g → GoodQRev M sem Qr D' σ' g

/-- **What the pool with its parts keeps along a step of the RA pool**: it stays good, for any
postcondition of the main thread, and the main thread stays in it. -/
structure PoolKeeps (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml)
    (t₀ : 𝔸) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X) (D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) :
    Prop where
  /-- the pool stays good -/
  good : GoodKept M sem g D σ D' σ'
  /-- the main thread stays in the pool -/
  main : t₀ ∈ σ.pool.dom → t₀ ∈ σ'.pool.dom

end RAV

end SSA
