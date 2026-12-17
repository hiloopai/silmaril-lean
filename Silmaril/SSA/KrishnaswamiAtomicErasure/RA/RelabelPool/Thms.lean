module

public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
import Silmaril.Proofs.SSA.KrishnaswamiAtomicErasure.RA.RelabelPool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/RelabelPool.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

/-! ## Two pools, the second the first read along a map of signatures -/

namespace RAV

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X : Type} [Nominal 𝔸 X]

variable {f : ActSig.Hom 𝔸 S S'} {hf : f.RetBij} {σ : St 𝔸 S X} {τ : St 𝔸 S' X}

/-! ## The triples of a pool with its ghost steps erased -/

section Erases

variable [Infinite 𝔸] {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem}
  {G : S.Kind → Prop} {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (X × RA.View 𝔸 × Mem)}

/-- **The triple of the RA pool holds of the pool with its ghost steps erased**, if it holds of
the pool, on an equivariant machine with views whose ghost steps stutter: no run faults, and each
exit, with the view of the main thread, is an exit of the pool. -/
theorem RPoolTripleV.erases (hE : MR.Equivariant) (hG : RStutters MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) (ht : RPoolTripleV MR σ PR QR) : RPoolTripleV MR τ PR QR :=
  RPoolTripleV.proof_erases hE hG h ht

/-- **The total triple of the RA pool holds of the pool with its ghost steps erased**, if it
holds of the pool: a run of the erasure that diverges is one of the pool, and a run of the
erasure that ends in a deadlock gives a run of the pool that ends in a deadlock or diverges. -/
theorem RPoolTripleTotalV.erases (hE : MR.Equivariant) (hG : RStutters MR G) {σ τ : St 𝔸 S X}
    (h : PErases G σ τ) (ht : RPoolTripleTotalV MR σ PR QR) : RPoolTripleTotalV MR τ PR QR :=
  RPoolTripleTotalV.proof_erases hE hG h ht

end Erases

end RAV

end SSA
