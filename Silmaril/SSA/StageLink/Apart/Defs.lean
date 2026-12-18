module

public import Silmaril.SSA.KrishnaswamiFreeShown.Thread.PoolLazyPreStart.Defs

/-! Thread and result IDs in Neel Krishnaswami's loop stage.
See `docs/ssa/ssa-v2/comparisons/stage-link.md`. -/

@[expose] public section

universe u

namespace SSA.Pool.StageLink

variable {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W Fml Z Y Q : Type u}

/-- Separate the running **and returned** IDs of the round from all running,
returned and privately allocated IDs in the liberal environment. -/
def Apart (σ : Cfg 𝔸 S W Fml Z) (o : SSA.SC.Pool.LibSt 𝔸 S W Fml Y Q) : Prop :=
  Disjoint (σ.pool.dom ∪ σ.out.dom) (o.pool.pool.dom ∪ o.pool.out.dom ∪ o.priv)

end SSA.Pool.StageLink
