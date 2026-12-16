module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidInv.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolFrameRun.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolSync.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidFrame.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

/-!
# The frame, for a triple on runs (invariant-safety.md §4, (J1))

A tree that is valid on runs with a part is valid with a frame beside it, for the postcondition beside
the frame: for a thread that does not stop.  The proof is the simulation of the frame
(`frame_sim_of`, `PoolFrameRun.lean`), in one direction: a run of the pool with `p · f` beside `E` is a
run of the pool with `p` beside `E` with `f`.  The pool with `p` is valid there, and that is what the
frame asks of the invariant (`FrSound`, `frInv_sound`).

What is new is how the lines of (R) come back along the relation:

* `ThrFault.unframe`: **a fault with a frame is a fault without**, of a thread that is not at `stop`.
  The fault of a thread is for some frame of its part (`PoolFault.lean`): that frame with `f` is a frame
  of the part without `f`.  At `stop` it is not so: a part with the frame need not be in the formula
  of the run token.
* `FrGone`: once the environment with `f` has taken the result of `t`, the pool has no thread and no
  result of `t`.  `FrGone.reach`.  The relation of the frame does not say it, and (R-r) needs it.
* `FrRelOf.okAt`: a state of the pool with the frame is as (R) asks, for the postcondition beside the
  frame, if the related state is in order and as (R) asks.
* `ValidRuns.frame`: **(frame).**
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

/-- The names known have `t`; and once the environment with `f` has taken the result of `t`, the pool
has no thread and no result of `t`. -/
def FrGone (E : Env 𝔸 W Fml X) (t : 𝔸)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))) : Prop :=
  t ∈ v.1 ∧ (v.2.2.2 = none → t ∉ v.2.1.pool.dom ∧ t ∉ v.2.1.out.dom)

end Pool

end SSA
