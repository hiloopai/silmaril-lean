module

public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolRename.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The runs of a pool beside an environment with names, renamed

* `stSmul π u`: a state of a pool beside an environment, permuted: the names known, the pool, and the
  state of the environment.
* `EStep.smul`, `EMove.smul`: the steps and the moves are equivariant, when the parts and the moves
  of the environment are.
* `sys_smul`: for an environment with names, a permutation that fixes the names it has for good
  takes runs to runs.
* `Ends.smul`, `Covers.smul`, `DivAt.smul`, `Infs.smul`: what a pool shows, permuted.
* `Covers.rename`, `DivAt.rename`: from a state whose names are known, a run to a state of the
  environment renamed by a permutation that fixes the names known is a run to the state itself.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-- A state of a pool beside an environment, permuted. -/
def stSmul {Q : Type u} [SMul (FinPerm 𝔸) Q] (π : FinPerm 𝔸)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q) : Finset 𝔸 × Cfg 𝔸 S W Fml X × Q :=
  (u.1.map π.toEmbedding, π • u.2.1, π • u.2.2)

end Pool

end SSA
