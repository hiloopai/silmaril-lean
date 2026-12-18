module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyBack.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Defs

/-!
# A tree reader at a lazy collection

Independent Silmaril construction for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (e), (h), revision
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stage-absorption.md`.
-/

@[expose] public section

universe u

namespace SSA.Pool.StageAbsorption

open Nom SSA.Ve2a996fe.SC.Pool
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]

/-- A backward target at the first collection. Follow every surviving thread
by the tree reader `d`. The outbox must be empty on both sides of this reading.
Then take the released, empty-ghost target with the identity reader. The lazy
rest and the bindings are exactly those of the actual collection. -/
def BackAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (F : E.Q → Prop)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (bs : List (𝔸 × 𝔸)) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml Z) (x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))
    (q : LibSt 𝔸 S W Fml Y E.Q) : Prop :=
  ∃ ρ, PRel (Cont d) NoRes σ ρ ∧
    LzBackT M sem E F id bs ⟨∅⟩ D ρ (LzSt.shown x) x (D ∪ (bs.map Prod.snd).toFinset)
      ((bdPerm bs • x.pool).withTbl σ.toTbl) q

end SSA.Pool.StageAbsorption
