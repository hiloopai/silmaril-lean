module

public import Silmaril.SSA.Krishnaswami9BA.RA.PoolAdequacy.Thms
public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Thms

/-!
# Closed RA adequacy from validity on SC runs

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/ra/later.md` §8,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
This is a new invariant for the unchanged non-atomic `RAV.Over` machine.
-/

@[expose] public section

namespace SSA.Refinement.ClosedOver

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- Relate an RA scheduler cut to the SC pool with its parts beside an idle frame.
Keep the main thread in the pool until its return so its part still has a current view. -/
structure Linked (R : Over M Mem) (sem : Fml → Set (Part 𝔸 W Fml))
    (Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (t₀ : 𝔸) (g : Part 𝔸 W Fml) (D : Finset 𝔸)
    (c : St 𝔸 S X × Views 𝔸) (m : Mem) (σ : Cfg 𝔸 S W Fml X) : Prop where
  rel : ClosedOutcomes.Related M sem Post t₀ g D c.1 (R.erase m) σ
  cur : CurAll R t₀ c.2 σ m
  main : t₀ ∈ σ.pool.dom

end SSA.Refinement.ClosedOver
