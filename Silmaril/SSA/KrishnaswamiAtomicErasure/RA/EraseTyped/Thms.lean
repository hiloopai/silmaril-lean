module

public import Silmaril.SSA.KrishnaswamiRunOrder.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.RelabelPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {R : Over M Mem}
  {G : S.Kind → Prop}

/-- **The triple in the RA form holds of the pool with its ghost steps erased**, if it holds of
the pool: no run faults, and each exit, with the view of the main thread, is an exit of the
pool. -/
theorem _root_.SSA.RunOrder.RAV.Over.PoolTripleV.erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X} (h : PErases G σ τ)
    {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleV σ PR QR) : R.PoolTripleV τ PR QR :=
  RPoolTripleV.erases R.equivariant hG h ht

/-- **The total triple in the RA form holds of the pool with its ghost steps erased**, if it
holds of the pool: a run of the erasure that diverges is one of the pool, and a run of the
erasure that ends in a deadlock gives a run of the pool that ends in a deadlock or diverges. -/
theorem _root_.SSA.RunOrder.RAV.Over.PoolTripleTotalV.erases (hG : RStutters R.MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}
    (ht : R.PoolTripleTotalV σ PR QR) : R.PoolTripleTotalV τ PR QR :=
  RPoolTripleTotalV.erases R.equivariant hG h ht

end RAV

end SSA
