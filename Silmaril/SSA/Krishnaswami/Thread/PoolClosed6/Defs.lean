module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed5.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolEnv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Closed programs, beside the environment that does not move (4.8, Proposition 4; (P5))

`Thread/PoolClosed5.lean` has (P5) for the runs `RunG` and the divergence `DivG` of a pool beside one
part `g`.  Here these are what the pool shows beside an environment of `Thread/PoolEnv.lean`.

* `Env.still X g`: the environment with one state, whose part is `g`, and no move.
  `Env.still_named`: it is an environment with names, and has the names of `g` for good.
  `start_still`: the names of the pool of one thread beside it are known.
* `reach_still_iff`, `div_still_iff`: the runs of a pool beside it are `RunG`, and its divergence is
  `DivG`.  `ends_still_iff`, `divAt_still_iff`, `covers_still`, `not_infs_still`: what a pool shows beside it.
* `Cfg.closed_eq_one`: the pool of a closed program is the pool of one thread with the empty table.
* `RunG.res_eq`: for a machine that invents no name, the names that a run made, among those of its
  result and its last state, are the names that were not known at the start.
* `exitsTo_closed_iff_ends`: **(P5), the results.**  The outcomes of the scheduler are `νB. (x, w')`
  for the `Ends` of the pool of the one thread beside `Env.still X g`, with `x` in the outbox and `w'` the
  whole; `B` is the names of `(x, w')` that were not known at the start.
* `diverges_closed_iff_divAt`: **(P5), divergence.**  The scheduler diverges exactly if the pool of the
  one thread has `DivAt` beside `Env.still X g`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- The environment with one state, whose part is `g`, and no move. -/
def Env.still (X : Type u) (g : Part 𝔸 W Fml) : Env 𝔸 W Fml X where
  Q := PUnit
  part := fun _ => g
  move := fun _ _ _ _ _ _ => False

/-- The permutations do not move the one state. -/
instance Env.still.instMulAction (g : Part 𝔸 W Fml) :
    MulAction (FinPerm 𝔸) (Env.still X g).Q where
  smul _ u := u
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end Pool

end SSA
