module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolUnframe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolCarry.Thms

/-! Observing a surviving lock in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.LockAnnotations.Table

universe u

/-- Create a lock, return a value computed from its name and leave it live. -/
noncomputable def create {A F X : Type u} {S : ActSig.{u}}
    (R : F) (k : A → X) : Tree (thrSigF A F S).R X :=
  Pool.newlockN R fun a => Tree.ret (k a)

end SSA.LockAnnotations.Table
