module

public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms

/-! # Reading the surviving children of a loop

Independent Silmaril construction for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (e), (h), revision
`b8884ccbb1015da71537e83bd9d5c1c0ff11c642`.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/stage-reader.md`.
-/

@[expose] public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

/-- Every state reachable from this pool has an empty round outbox.
This is a property of the given observer, including its possible moves. -/
def EmptySuffix (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (A : Env 𝔸 W Fml X) (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × A.Q) : Prop :=
  ∀ u', (sys M sem A).Reach u u' → u'.2.1.out = FMap.empty

/-- A reader binds each live thread of a fitting round with no reachable
returns. The two sides have exactly the same names and observer state. -/
structure Reading (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (A : Env 𝔸 W Fml X) (d : X → Tree (thrSigF 𝔸 Fml S).R Z)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × A.Q) (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × A.Q) : Prop where
  names : v.1 = u.1
  state : v.2.2 = u.2.2
  pool : PRel (Cont d) NoRes u.2.1 v.2.1
  fit : Fits sem u.2.1 (A.part u.2.2)
  empty : EmptySuffix M sem A u

end SSA.Pool.StageReader
