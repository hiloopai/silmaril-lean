module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRLoop.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolHolesR.lean
   Revision 9daa368d952fdf2143a269b7e345d5d424755cbb. See docs/ssa/ssa-v2/krishnaswami-pool-contexts.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {H : ActSig.{u}} [∀ k, Nominal 𝔸 (H.Arg k)] [∀ k, Nominal 𝔸 (H.Ret k)]

/-- `r ≤ r'` on runs at the types `ty`: `r k γ ≤ r' k γ` on runs at each part of the precondition of `k`
at `γ`. -/
def Fill.LeR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    Pool.LeRet M sem D (r k γ) (r' k γ) p

/-- `r ≃ r'` on runs at the types `ty`: `r k γ ≃ r' k γ` on runs at each part of the precondition of `k`
at `γ`. -/
def Fill.EquivR (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (ty : HoleTy 𝔸 W Fml H)
    (s : Finset 𝔸) (r r' : Fill 𝔸 S Fml H) : Prop :=
  ∀ k (γ : H.Arg k) D p, s ⊆ D → supp γ ⊆ D → supp p ⊆ D → p ∈ ty.pre k γ →
    Pool.EquivRet M sem D (r k γ) (r' k γ) p

end Pool

end SSA
