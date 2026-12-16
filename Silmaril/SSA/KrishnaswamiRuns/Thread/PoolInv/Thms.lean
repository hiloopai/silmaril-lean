module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolInv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolInv.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- **No fault along the runs gives the invariant**, from a state that fits and whose names are
known: the pool fits along a run, and the names known support it. -/
theorem Sound.of_known [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known E u.1 u.2.1 u.2.2) (hF : Fits sem u.2.1 (E.part u.2.2))
    (hn : ∀ u', (sys M sem E).Reach u u' → ¬ LFault M sem u'.1 u'.2.1) : Sound M sem E u :=
  Sound.proof_of_known hW hK hF hn

end Pool

end SSA
